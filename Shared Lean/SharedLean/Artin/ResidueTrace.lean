import Mathlib.RingTheory.Frobenius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Residue power maps in an induced character

An arbitrary power map on a residue ring that admits a lift has a
single left inertia coset of lifts. Intersecting the conjugated coset
with a subgroup computes exactly the subgroup terms in the induced
trace, even when the inertia group is nontrivial.
-/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace SharedLean.Artin
variable {G R V : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
    {q : ℕ} {P : Ideal R} {g : G}

def LiftsPower (P : Ideal R) (q : ℕ) (g : G) : Prop := ∀ y : R, g • y - y ^ q ∈ P

theorem LiftsPower.conjugate (h : LiftsPower P q g) (x : G) :
    LiftsPower (x • P) q (x * g * x⁻¹) := by
  intro y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul] using h (x⁻¹ • y)

theorem LiftsPower.conjugate_iff (x : G) :
    LiftsPower (x⁻¹ • P) q (x⁻¹ * g * x) ↔ LiftsPower P q g := by
  constructor
  · intro h
    simpa [mul_assoc] using h.conjugate x
  · intro h
    simpa only [inv_inv] using h.conjugate x⁻¹

theorem LiftsPower.coset (h : LiftsPower P q g) (i : G) :
    LiftsPower P q (i * g) ↔ i ∈ P.inertia G := by
  constructor
  · intro hi y
    have hm := P.sub_mem (hi (g⁻¹ • y)) (h (g⁻¹ • y))
    simpa [mul_smul] using hm
  · intro hi y
    simpa [mul_smul] using P.add_mem (hi (g • y)) (h y)

variable [AddCommMonoid V]

def supported (H : Subgroup G) (f : H → V) (g : G) : V :=
  if h : g ∈ H then f ⟨g,h⟩ else 0

variable [Fintype G]

def residueTrace (P : Ideal R) (q : ℕ) (H : Subgroup G) (f : H → V) : V :=
  ∑ y : H, if LiftsPower P q y.val then f y else 0

theorem residueTrace_eq (H : Subgroup G) (f : H → V) :
    residueTrace P q H f = ∑ y : G, if LiftsPower P q y then supported H f y else 0 := by
  let v (y : G) := if LiftsPower P q y then supported H f y else 0
  have he : ∑ y : G, v y = ∑ y ∈ univ.filter (· ∈ H), v y := by
    symm
    refine sum_subset (filter_subset _ _) fun y hy hn => ?_
    have hn' : y ∉ H := fun h => hn (mem_filter.mpr ⟨hy,h⟩)
    simp [v, supported, hn']
  have hf : ∑ y ∈ univ.filter (· ∈ H), v y = ∑ y : H, v y.val :=
    sum_subtype _ (by simp) v
  change residueTrace P q H f = ∑ y : G, v y
  rw [he, hf]
  simp [residueTrace, v, supported]

theorem LiftsPower.trace (h : LiftsPower P q g) (H : Subgroup G) (f : H → V) (x : G) :
    ∑ i : P.inertia G, supported H f (x⁻¹ * (i.val * g) * x) =
      residueTrace (x⁻¹ • P) q H f := by
  let e : G ≃ G := (Equiv.mulRight g).trans (MulAut.conj x⁻¹).toEquiv
  rw [residueTrace_eq, ← sum_subtype (univ.filter (· ∈ P.inertia G)) (by simp)
    (fun i : G => supported H f (x⁻¹ * (i * g) * x)), sum_filter]
  apply Fintype.sum_equiv e
  intro i
  have he : e i = x⁻¹ * (i * g) * x := by simp [e]
  rw [he]
  simp only [conjugate_iff, h.coset]

end SharedLean.Artin
