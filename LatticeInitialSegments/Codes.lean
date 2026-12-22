module
public import Mathlib.Computability.Partrec
public import Mathlib.Logic.Equiv.Fintype
public import LatticeInitialSegments.Stage

/-! Natural number codes. All quantifiers in the verifier are bounded.
A lattice description lists its size, bottom, top, join matrix and meet matrix.
A table pairs its size with a three-dimensional array indexed by label and letters. -/
@[expose] public section
namespace LIS.Code

def get (c i : ℕ) := ((Encodable.decode (α := List ℕ) c).getD []).getD i 0

def pack {n : ℕ} (f : Fin n → ℕ) := Encodable.encode (List.ofFn f)

@[simp] theorem get_pack {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    get (pack f) i = f i := by
  simp [get,pack,List.getD,i.isLt]

def size (t : ℕ) := t.unpair.1
def bits (t : ℕ) := t.unpair.2
def R (t k x y : ℕ) := get (get (get (bits t) k) x) y = 1
def sup (d k l : ℕ) := get (get (get d 3) k) l
def inf (d k l : ℕ) := get (get (get d 4) k) l

def All (n : ℕ) (p : ℕ → Prop) := ∀ i : Fin n, p i
def Ex (n : ℕ) (p : ℕ → Prop) := ∃ i : Fin n, p i

def Valid (d t : ℕ) :=
  (All (get d 0) fun k =>
    (All (size t) fun x => R t k x x) ∧
    (All (size t) fun x => All (size t) fun y => R t k x y → R t k y x) ∧
    (All (size t) fun x => All (size t) fun y => All (size t) fun z =>
      R t k x y → R t k y z → R t k x z)) ∧
  (All (size t) fun x => All (size t) fun y => R t (get d 1) x y) ∧
  (All (size t) fun x => All (size t) fun y => (R t (get d 2) x y ↔ x = y)) ∧
  (All (get d 0) fun k => All (get d 0) fun l => All (size t) fun x =>
    All (size t) fun y => (R t (sup d k l) x y ↔ R t k x y ∧ R t l x y))

def Start (d t : ℕ) := Valid d t ∧
  All (get d 0) fun k => All (get d 0) fun l => ¬ sup d k l = l →
    Ex (size t) fun x => Ex (size t) fun y => R t l x y ∧ ¬ R t k x y

def Copy (d t u f : ℕ) :=
  (All (size t) fun x => get f x < size u) ∧
  (All (get d 0) fun k => All (size t) fun x => All (size t) fun y =>
    (R u k (get f x) (get f y) ↔ R t k x y))

def Prefix (d t u : ℕ) := size t ≤ size u ∧
  All (get d 0) fun k => All (size t) fun x => All (size t) fun y =>
    (R u k x y ↔ R t k x y)

def Meet (d t u : ℕ) :=
  All (get d 0) fun k => All (get d 0) fun l =>
  All (size t) fun x => All (size t) fun y => R t (inf d k l) x y →
  Ex (size u) fun a => Ex (size u) fun b => Ex (size u) fun c =>
    R u k x a ∧ R u l a b ∧ R u k b c ∧ R u l c y

def Hom (d t u bound : ℕ) :=
  All (size t) fun p => All (size t) fun q => All (size t) fun x => All (size t) fun y =>
    (All (get d 0) fun k => R t k p q → R t k x y) →
    Ex bound fun f => Ex bound fun g => Ex bound fun h =>
      Copy d t u f ∧ Copy d t u g ∧ Copy d t u h ∧
      get f p = x ∧ get f q = get g q ∧ get g p = get h p ∧ get h q = y

/-- A candidate pairs the new table with an upper bound on witness codes.
Stage n also takes care of table code n if it is valid. -/
def Step (d t n w : ℕ) :=
  Valid d (size w) ∧ Prefix d t (size w) ∧ Meet d t (size w) ∧ Hom d t (size w) (bits w) ∧
  (Valid d n → Ex (bits w) fun f => Copy d n (size w) f) ∧
  size n ≤ size (size w)

end LIS.Code
