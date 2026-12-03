import Midnight.SHA256.Spec

/-!
The statement at any message length `n`. The boards use 134 bytes, the length mainnet
`ZswapOutput` hashes (three blocks, the last carrying 6 message bytes and mostly padding), and 183
bytes (three blocks with no spare padding: the last carries 55 message bytes, `0x80` and the bit
length). The reference is Clean's `Specs.SHA256.sha256`; `pad_eq_blocks` only names its blocks for
the circuit proofs.
-/
namespace Midnight.SHA256.MultiBlock.Spec

abbrev Message (n : Nat) := Vector Nat n

def Bytes {n : Nat} (message : Message n) : Prop := ∀ i : Fin n, message[i] < 256

/-- The zero bytes after `0x80`, as Clean's `Specs.SHA256.pad` counts them. -/
def zeroCount (n : Nat) : Nat := (55 + 64 - n % 64) % 64

/-- The bit length as eight big-endian bytes, as Clean's `Specs.SHA256.pad` writes them. -/
def lengthBytes (n : Nat) : List Nat :=
  [n * 8 / 2^56 % 256, n * 8 / 2^48 % 256, n * 8 / 2^40 % 256, n * 8 / 2^32 % 256,
    n * 8 / 2^24 % 256, n * 8 / 2^16 % 256, n * 8 / 2^8 % 256, n * 8 % 256]

/-- The message, `0x80`, the zeros and the 64-bit big-endian bit length. -/
def paddedBytes {n : Nat} (message : Message n) : List Nat :=
  message.toList ++ [128] ++ List.replicate (zeroCount n) 0 ++ lengthBytes n

def blockCount (n : Nat) : Nat := (n + 9 + zeroCount n) / 64

theorem paddedBytes_length {n : Nat} (message : Message n) :
    (paddedBytes message).length = 64 * blockCount n := by
  simp only [paddedBytes, lengthBytes, blockCount, zeroCount, List.length_append,
    Vector.length_toList, List.length_cons, List.length_nil, List.length_replicate]
  omega

def blockBytes {n : Nat} (message : Message n) (index : Nat) : Vector Nat 64 :=
  Vector.mapFinRange 64 fun j => (paddedBytes message).getD (64 * index + j.val) 0

def block {n : Nat} (message : Message n) (index : Nat) : Vector Nat 16 :=
  Specs.SHA256.bytesToBlock (blockBytes message index)

def blocks {n : Nat} (message : Message n) : List (Vector Nat 16) :=
  (List.range (blockCount n)).map (block message)

theorem pad_eq_blocks {n : Nat} (message : Message n) :
    Specs.SHA256.pad message.toList = blocks message := by
  have count : (paddedBytes message).length / 64 = blockCount n := by
    rw [paddedBytes_length]; omega
  unfold Specs.SHA256.pad blocks block blockBytes
  rw [← count]
  simp [paddedBytes, lengthBytes, zeroCount]

def hashWords {n : Nat} (message : Message n) : Vector Nat 8 :=
  Specs.SHA256.sha256 message.toList

theorem hashWords_eq_fold {n : Nat} (message : Message n) :
    hashWords message = (blocks message).foldl Specs.SHA256.compressBlock Specs.SHA256.H0 := by
  rw [hashWords, Specs.SHA256.sha256, pad_eq_blocks]

def digest {n : Nat} (message : Message n) : SHA256.Spec.Digest :=
  SHA256.Spec.encodeDigest (hashWords message)

theorem digest_byte_lt {n : Nat} (message : Message n) (i : Fin 32) : (digest message)[i] < 256 :=
  SHA256.Spec.encodeDigest_byte_lt _ i

end Midnight.SHA256.MultiBlock.Spec
