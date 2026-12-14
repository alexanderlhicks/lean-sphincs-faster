module

public import Fast.ViewVerify

@[expose] public section

namespace leanSphincs.Fast

open Spec

def verify (pk message signature : Bytes) : Bool :=
  if signature.length ≠ SIG then false else
    ViewVerify.verify pk message (Span.ofBytes signature)

end leanSphincs.Fast
