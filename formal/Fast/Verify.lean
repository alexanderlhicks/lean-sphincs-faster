module

public import Fast.ViewVerify

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- Borrow the signature buffer directly. The driver checks its exact size
before reading any opening. -/
def verifyBuffer (pk message : Bytes) (signature : ByteArray) : Bool :=
  ViewVerify.verify pk message ⟨signature, 0, signature.size, by simp⟩

/-- Copy the list once. Check the bound every eight bytes so that even an
oversized input copies at most SIG + 8 bytes. -/
def fillSignature (bytes : @& Bytes) (buf : ByteArray) : ByteArray :=
  if buf.size > SIG then buf else
    match bytes with
    | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      let buf := (((buf.push a).push b).push c).push d
      fillSignature rest ((((buf.push e).push f).push g).push h)
    | tail => tail.foldl ByteArray.push buf

def signatureBuffer (bytes : Bytes) : ByteArray :=
  fillSignature bytes (ByteArray.emptyWithCapacity (SIG + 8))

def verify (pk message signature : Bytes) : Bool :=
  verifyBuffer pk message (signatureBuffer signature)

end leanSphincs.Fast
