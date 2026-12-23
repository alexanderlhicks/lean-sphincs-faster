module

public import Fast.Compression

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak

/-- The WOTS and FORS-root compressions. Absorbing packed lanes awaits a
layout for the 42-byte header; these use the byte path. -/
def wots (P addr : Bytes) (ends : List Node) : Node :=
  compress P addr ends

def wotsAt (P : Bytes) (layer tree leaf : Nat) (ends : List Node) : Node :=
  compress P (adrs layer tree WOTS_PK leaf) ends

def fors (P addr : Bytes) (roots : List Node) : Node :=
  compress P addr roots

def forsAt (P : Bytes) (tree keypair : Nat) (roots : List Node) : Node :=
  compress P (adrs 0 tree FORS_ROOTS keypair) roots

end leanSphincs.Fast.VerifyCompression
