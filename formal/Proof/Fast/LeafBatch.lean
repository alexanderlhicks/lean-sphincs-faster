module

public import Fast.LeafBatch
public import Proof.Fast.Wots
public import Proof.Fast.Compression
public import HashSigTools.Proof.Leaf8
public import HashSigTools.Proof.Compression
public import HashSigTools.Proof.LeafInput
public import HashSigTools.Proof.KernelRfl

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

private def digestWords (x : List UInt64 × UInt64) : Node :=
  digestNode (Compression.absorbTail (pack (Vector.replicate 25 0)) x.1 x.2)

/-- The chains of one leaf, by chain index. -/
private def chains (t : Nat → Packed) (j : Nat) (v : Node) : Node :=
  (List.range' 0 (W - 1)).foldl (chainStep (t j)) v

/- Unfolding the fixed schedule checks, in every lane, each lane selection, chain index, shifted
lane and padding word against the list implementation, for arbitrary SHAKE states, headers and
chains. -/
kernel_rfl_theorem leaf8Gen_lanes : ∀ (c : Nat → Nat → Node → Node) (hd s0 : Eight.Wide)
    (carry : UInt64),
    (leaf8Gen (Eight.lift permute) (fun j x ↦ x.mapLanes fun k ↦ c k j) hd carry s0).unpack =
      let f k := digestWords (leafWords (c k) (Eight.lane hd k) carry
        (ShakeChains.squeezeLanes 5 (Eight.lane s0 k)))
      ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩⟩

private theorem ends_eq (t : Nat → Packed) (lanes : List UInt64) :
    Chain8.consume (Chain8.batch4 t (W - 1)) (Chain8.batch8 t (W - 1)) Chain8.prepend id 0 (V / 4)
      lanes =
    ShakeChains.consume (fun j xs ↦ ⟨chains t j xs.a, chains t (j + 1) xs.b, chains t (j + 2) xs.c,
      chains t (j + 3) xs.d⟩) 0 (V / 4) lanes := by
  rw [Chain8.consume_eq _ _ _ id (Chain8.batch8_eq _ _) (fun _ _ ↦ rfl)]
  refine congrArg (fun b ↦ ShakeChains.consume b 0 (V / 4) lanes) ?_
  funext j xs
  simp only [Chain8.batch4, Chain20.run_eq]
  rfl

private theorem digestNode_packed (s : Packed) :
    digestNode s = ⟨(packedDigest s)[0], (packedDigest s)[1], (packedDigest s)[2] &&& 0xFFFFFFFF⟩ :=
  rfl

private theorem leaf_eq (P S : Bytes) (layer tree i : Nat) (hp : P.length = N) :
    digestWords (leafWords (chains (withHeight (chainHeader P layer tree i)))
      (popRate (P ++ adrs layer tree WOTS_PK i)).1
      (Compression.headerCarry (P ++ adrs layer tree WOTS_PK i))
      (ShakeChains.lanes (P ++ adrs layer tree WOTS_PRF i ++ S) (V / 4))) =
      wotsPkNode P S layer tree i := by
  have hh : (P ++ adrs layer tree WOTS_PK i).length = 42 := by simp [hp, adrs, be_length, N]
  unfold wotsPkNode
  rw [ite_eq_left hp]
  unfold compress Compression.digest Chain8.endpoints
  dsimp only
  rw [ends_eq]
  rw [ite_eq_left ⟨hh, by
    have := groups_length (fun j xs ↦ ⟨chains (withHeight (chainHeader P layer tree i)) j xs.a,
      chains (withHeight (chainHeader P layer tree i)) (j + 1) xs.b, chains (withHeight (chainHeader P layer tree i)) (j + 2) xs.c,
      chains (withHeight (chainHeader P layer tree i)) (j + 3) xs.d⟩) 0 (V / 4)
      (ShakeChains.lanes (P ++ adrs layer tree WOTS_PRF i ++ S) (V / 4))
    omega⟩]
  unfold leafWords digestWords
  dsimp only
  rw [digestNode_packed]
  rfl

private theorem adrs_split (P : Bytes) (layer tree typ leaf : Nat) (rest : Bytes) :
    P ++ adrs layer tree typ leaf ++ rest =
      (P ++ be 1 layer ++ be 8 tree ++ be 1 typ) ++ (indexBytes leaf ++ (be 4 0 ++ be 4 0 ++ rest)) := by
  simp [adrs, indexBytes, be4_bytes]

private theorem prefix_length (P : Bytes) (hp : P.length = N) (layer tree typ : Nat) :
    (P ++ be 1 layer ++ be 8 tree ++ be 1 typ).length = 30 := by
  simp [hp, be_length, N]

private theorem prf_eq (P S : Bytes) (hp : P.length = N) (hs : S.length < 94) (layer tree i : Nat) :
    withLeaf (shakeBlock (P ++ adrs layer tree WOTS_PRF 0 ++ S)) i =
      shakeBlock (P ++ adrs layer tree WOTS_PRF i ++ S) := by
  rw [adrs_split, adrs_split]
  exact withLeaf_shakeBlock _ _ (prefix_length P hp _ _ _)
    (by simp [be_length, HashSigTools.Keccak.rate]; omega) i

private theorem pk_eq (P : Bytes) (hp : P.length = N) (layer tree i : Nat) :
    withLeaf (popRate (P ++ adrs layer tree WOTS_PK 0)).1 i = (popRate (P ++ adrs layer tree WOTS_PK i)).1 := by
  have e (j : Nat) : P ++ adrs layer tree WOTS_PK j =
      (P ++ be 1 layer ++ be 8 tree ++ be 1 WOTS_PK) ++ (indexBytes j ++ (be 4 0 ++ be 4 0)) := by
    simp [adrs, indexBytes, be4_bytes]
  rw [e, e]
  exact withLeaf_popRate _ _ (prefix_length P hp layer tree WOTS_PK) (by simp [be_length]) i

private theorem chain_eq (P : Bytes) (hp : P.length = N) (layer tree i : Nat) :
    withLeaf (chainHeader P layer tree 0) i = chainHeader P layer tree i := by
  have := withLeaf_singleInit _ (prefix_length P hp layer tree CHAIN) i
  simpa [chainHeader, chainHead, treePrefix, indexBytes, be4_bytes] using this

private theorem carry_eq (P : Bytes) (hp : P.length = N) (layer tree i : Nat) :
    Compression.headerCarry (P ++ adrs layer tree WOTS_PK 0) =
      Compression.headerCarry (P ++ adrs layer tree WOTS_PK i) := by
  simp [Compression.headerCarry, adrs, List.getD_eq_getElem?_getD, hp, be_length, N]

private theorem short_leaf (P S : Bytes) (layer tree i : Nat) (hp : P.length = N) (hs : S.length < 94) :
    digestWords (leafWords (chains (withHeight (withLeaf (templates P S layer tree).chain i)))
      (withLeaf (templates P S layer tree).pk i) (templates P S layer tree).carry
      (ShakeChains.squeezeLanes 5 (permute (withLeaf (templates P S layer tree).prf i)))) =
      wotsPkNode P S layer tree i := by
  have hl : (P ++ adrs layer tree WOTS_PRF i ++ S).length < HashSigTools.Keccak.rate := by
    simp [hp, adrs, be_length, N, HashSigTools.Keccak.rate]; omega
  simp only [templates]
  rw [prf_eq P S hp hs, pk_eq P hp, chain_eq P hp, carry_eq P hp layer tree i,
    ← leaf_eq P S layer tree i hp, lanes_short _ _ hl]
  rfl

private theorem chains8_eq (tc : Eight.Wide) :
    (fun j x ↦ Chain8.runNodes (withHeight8 tc j) x 0 (W - 1)) =
      fun j x ↦ x.mapLanes fun k ↦ chains (withHeight (Eight.lane tc k)) j := by
  funext j x
  rw [Chain8.runNodes_lanes]
  congr 1
  funext k v
  congr 2
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

set_option maxRecDepth 65536 in
theorem run8With_eq (P S : Bytes) (layer tree : Nat) (hp : P.length = N) (hs : S.length < 94)
    (xs : Eight Nat) :
    run8With (templates P S layer tree) xs = xs.map (wotsPkNode P S layer tree) := by
  unfold run8With leaf8With
  rw [chains8_eq, Eight.permuteWide_eq, leaf8Gen_lanes]
  simp only [Eight.map, Four.map, ← short_leaf P S layer tree _ hp hs]
  rfl

theorem run8_eq (P S : Bytes) (layer tree : Nat) (xs : Eight Nat) :
    run8 P S layer tree xs = xs.map (wotsPkNode P S layer tree) := by
  unfold run8
  split
  · rename_i h
    exact run8With_eq P S layer tree h.1 h.2 xs
  · rfl

theorem generate_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generate P S layer tree xs = xs.map (wotsPkNode P S layer tree) := by
  unfold generate
  split
  · rename_i h
    exact mapBatches_eq _ _ _ (run8With_eq P S layer tree h.1 h.2) (fun _ ↦ rfl) xs
  · rfl

end leanSphincs.Fast.LeafBatch
