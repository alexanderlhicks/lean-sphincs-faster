module

public import Fast.VerifyCompression

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak

theorem wots_eq (P addr : Bytes) (ends : List Node) :
    wots P addr ends = compress P addr ends := rfl

theorem fors_eq (P addr : Bytes) (roots : List Node) :
    fors P addr roots = compress P addr roots := rfl

theorem wotsAt_eq (P : Bytes) (layer tree leaf : Nat) (ends : List Node) :
    wotsAt P layer tree leaf ends = compress P (adrs layer tree WOTS_PK leaf) ends := rfl

theorem forsAt_eq (P : Bytes) (tree keypair : Nat) (roots : List Node) :
    forsAt P tree keypair roots = compress P (adrs 0 tree FORS_ROOTS keypair) roots := rfl

end leanSphincs.Fast.VerifyCompression
