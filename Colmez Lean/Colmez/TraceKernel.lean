import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# The simultaneous scalar trace kernel in §§4 and 6

Here `n = N - 1` and `s` is the finite set of places over the selected factor
of `N`. The operators are the actual linear actions on the ambient space. We
use telescoping on invariant subspaces. No simultaneous diagonalization or
division in a finite-place lattice is required.
-/

noncomputable section

open Finset Module Submodule

namespace Colmez.TraceKernel

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma end_mul_apply (f g : Module.End K V) (x : V) : (f * g) x = f (g x) := rfl

def cyclicTrace (n : ℕ) (T : Module.End K V) : Module.End K V :=
  ∑ i ∈ range n, T ^ i

def source (n : ℕ) (T : ι → Module.End K V) (s : Finset ι) : Submodule K V :=
  ⨅ i ∈ s, LinearMap.ker (cyclicTrace n (T i))

@[simp] theorem mem_source {n : ℕ} {T : ι → Module.End K V} {s : Finset ι} {x : V} :
    x ∈ source n T s ↔ ∀ i ∈ s, cyclicTrace n (T i) x = 0 := by
  simp [source, Submodule.mem_iInf]

@[simp] theorem source_empty (n : ℕ) (T : ι → Module.End K V) :
    source n T ∅ = ⊤ := by simp [source]

theorem source_insert [DecidableEq ι] (n : ℕ) (T : ι → Module.End K V)
    (i : ι) (s : Finset ι) :
    source n T (insert i s) = source n T s ⊓ LinearMap.ker (cyclicTrace n (T i)) := by
  ext x
  simp [and_comm]

theorem invariant {n : ℕ} {T : ι → Module.End K V} {s : Finset ι}
    {U : Module.End K V} (hc : ∀ i ∈ s, Commute (T i) U) {x : V}
    (hx : x ∈ source n T s) : U x ∈ source n T s := by
  apply mem_source.mpr
  intro i hi
  have hu : Commute (cyclicTrace n (T i)) U :=
    Commute.sum_left _ _ _ fun j _ ↦ (hc i hi).pow_left j
  rw [← end_mul_apply, hu.eq, end_mul_apply, mem_source.mp hx i hi, map_zero]

theorem trace_range_le_fixed {n : ℕ} {T : Module.End K V} (hT : T ^ n = 1) :
    LinearMap.range (cyclicTrace n T) ≤ LinearMap.ker (1 - T) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← end_mul_apply]
  unfold cyclicTrace
  rw [← neg_sub T 1, neg_mul, mul_geom_sum, hT, sub_self, neg_zero, LinearMap.zero_apply]

/-- `(1-T)P` is the kernel of the trace inside *any* invariant subspace `P`.
The backwards implication divides by `n` only in the ambient vector space. -/
theorem map_difference {n : ℕ} {T : Module.End K V}
    (hn : (n : K) ≠ 0) (hT : T ^ n = 1) (P : Submodule K V)
    (hP : ∀ x ∈ P, T x ∈ P) :
    P.map (1 - T) = P ⊓ LinearMap.ker (cyclicTrace n T) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨P.sub_mem hx (hP x hx), ?_⟩
    change cyclicTrace n T ((1 - T) x) = 0
    rw [← end_mul_apply]
    unfold cyclicTrace
    rw [geom_sum_mul_neg, hT, sub_self, LinearMap.zero_apply]
  · intro x hx
    let Q := P.map (1 - T)
    have hpow (i : ℕ) : (T ^ i) x ∈ P := by
      induction i with
      | zero => simpa using hx.1
      | succ i ih => rw [pow_succ', end_mul_apply]; exact hP _ ih
    have hd (i : ℕ) : x - (T ^ i) x ∈ Q := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep : (T ^ i) x - T ((T ^ i) x) ∈ Q :=
          ⟨_, hpow i, rfl⟩
        rw [pow_succ', end_mul_apply, ← sub_add_sub_cancel x ((T ^ i) x)]
        exact Q.add_mem ih hstep
    have hs := Q.sum_mem (t := range n) (fun i _ ↦ hd i)
    have htr := LinearMap.mem_ker.mp hx.2
    unfold cyclicTrace at htr
    rw [sum_sub_distrib, sum_const, card_range, ← LinearMap.sum_apply, htr, sub_zero,
      ← Nat.cast_smul_eq_nsmul K] at hs
    simpa only [inv_smul_smul₀ hn] using Q.smul_mem (n : K)⁻¹ hs

/-- In free cyclic coordinates a fixed vector is determined by the zeroth
coordinate. This is the one-place dimension estimate used by `dimension`. -/
theorem fixed_dimension {n : ℕ} (hn : 0 < n) (T : Module.End K V)
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] (Fin n → W))
    (he : ∀ x i, e x i = e ((T ^ i.val) x) ⟨0, hn⟩) :
    n * finrank K (LinearMap.ker (1 - T)) ≤ finrank K V := by
  let U := LinearMap.ker (1 - T)
  let f : U →ₗ[K] W := (LinearMap.proj ⟨0, hn⟩).comp (e.toLinearMap.comp U.subtype)
  have hfix (x : U) (i : ℕ) : (T ^ i) x.val = x.val := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', end_mul_apply, ih]
      exact (sub_eq_zero.mp (show x.val - T x.val = 0 from x.property)).symm
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    funext i
    rw [he x.val i, he y.val i, hfix, hfix]
    exact hxy
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simpa using Nat.mul_le_mul_left n (LinearMap.finrank_le_finrank_of_injective hinj)

/-- The exact denominator-cleared dimension inequality. Neither independence
of the different fixed spaces nor freeness for their joint action is needed. -/
theorem dimension [FiniteDimensional K V] {n : ℕ} (T : ι → Module.End K V)
    (s : Finset ι) (hT : ∀ i ∈ s, T i ^ n = 1)
    (hf : ∀ i ∈ s, n * finrank K (LinearMap.ker (1 - T i)) ≤ finrank K V) :
    n * finrank K V ≤ n * finrank K (source n T s) + s.card * finrank K V := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [source_empty]; simp
  | @insert i s hi ih =>
    specialize ih (fun j hj ↦ hT j (mem_insert_of_mem hj)) (fun j hj ↦ hf j (mem_insert_of_mem hj))
    let A := source n T s
    let F := cyclicTrace n (T i)
    have hr : n * finrank K (LinearMap.range F) ≤ finrank K V :=
      (Nat.mul_le_mul_left n (Submodule.finrank_mono
        (trace_range_le_fixed (hT i (mem_insert_self ..))))).trans (hf i (mem_insert_self ..))
    have hdim : finrank K A ≤ finrank K ↥(A ⊓ LinearMap.ker F) + finrank K (LinearMap.range F) := by
      have he := A.finrank_sup_add_finrank_inf_eq (LinearMap.ker F)
      have hs := (A ⊔ LinearMap.ker F).finrank_le
      have hF := F.finrank_range_add_finrank_ker
      omega
    have hdim' := Nat.mul_le_mul_left n hdim
    rw [Nat.mul_add] at hdim'
    rw [source_insert, card_insert_of_notMem hi, Nat.succ_mul]
    change n * finrank K V ≤ n * finrank K ↥(A ⊓ LinearMap.ker F) + _
    change n * finrank K V ≤ n * finrank K A + _ at ih
    omega

/-- An ordered presentation of the product of differences. -/
def differences (T : ι → Module.End K V) : List ι → Module.End K V
  | [] => 1
  | i :: l => (1 - T i).comp (differences T l)

/-- Every ordering gives exactly the simultaneous trace kernel. The image
identity also holds for repeated indices, although the norm bound then pays
for each repetition. -/
theorem range_differences [DecidableEq ι] {n : ℕ} (hn : (n : K) ≠ 0)
    (T : ι → Module.End K V) (hT : ∀ i, T i ^ n = 1) (hc : ∀ i j, Commute (T i) (T j))
    (l : List ι) : LinearMap.range (differences T l) = source n T l.toFinset := by
  induction l with
  | nil =>
    rw [List.toFinset_nil, source_empty]
    exact LinearMap.range_eq_top.mpr (fun x ↦ ⟨x, rfl⟩)
  | cons i l ih =>
    rw [differences, LinearMap.range_comp, ih, List.toFinset_cons, source_insert]
    exact map_difference hn (hT i) _ (fun _ hx ↦ invariant (fun j _ ↦ hc j i) hx)

/-- Intersect the finite-place lattices in `integral`. The function `size`
gives the pointwise supremum norm for each embedding, so no triangle
inequality for a *squared* norm is assumed. -/
structure Gauges (V A : Type*) [AddCommGroup V] where
  integral : AddSubgroup V
  size : A → V → ℝ
  nonneg : ∀ a x, 0 ≤ size a x
  sub_le : ∀ a x y, size a (x - y) ≤ size a x + size a y

variable {A : Type*} (G : Gauges V A)

def Gauges.short (B : ℝ) : Set V := {x | x ∈ G.integral ∧ ∀ a, G.size a x ^ 2 ≤ B}

def Gauges.preserves (T : Module.End K V) : Prop :=
  (∀ x ∈ G.integral, T x ∈ G.integral) ∧ ∀ a x, G.size a (T x) ≤ G.size a x

theorem Gauges.short_difference {B : ℝ} {T : Module.End K V} (hT : G.preserves T)
    {x : V} (hx : x ∈ G.short B) : (1 - T) x ∈ G.short (4 * B) := by
  refine ⟨G.integral.sub_mem hx.1 (hT.1 _ hx.1), ?_⟩
  intro a
  change G.size a (x - T x) ^ 2 ≤ _
  have hl : G.size a (x - T x) ≤ 2 * G.size a x := by
    linarith [G.sub_le a x (T x), hT.2 a x]
  have hs := pow_le_pow_left₀ (G.nonneg a (x - T x)) hl 2
  nlinarith [hx.2 a]

theorem Gauges.short_differences {B : ℝ} (T : ι → Module.End K V)
    (hp : ∀ i, G.preserves (T i)) (l : List ι) {x : V} (hx : x ∈ G.short B) :
    differences T l x ∈ G.short (4 ^ l.length * B) := by
  induction l with
  | nil => simpa [differences] using hx
  | cons i l ih =>
    rw [List.length_cons, pow_succ', mul_assoc, differences, LinearMap.comp_apply]
    exact G.short_difference (hp i) ih

/-- The spanning assertion of `lem:source`. The required input is a short
integral spanning set on the *unrestricted* free class level. -/
theorem short_span {n : ℕ} (hn : (n : K) ≠ 0)
    (T : ι → Module.End K V) (hT : ∀ i, T i ^ n = 1) (hc : ∀ i j, Commute (T i) (T j))
    (hp : ∀ i, G.preserves (T i)) (s : Finset ι) (B : ℝ)
    (hspan : span K (G.short B) = ⊤) :
    span K (↑(source n T s) ∩ G.short (4 ^ s.card * B)) = source n T s := by
  classical
  apply le_antisymm
  · exact span_le.mpr fun _ hx ↦ hx.1
  · let D := differences T s.toList
    have hd : LinearMap.range D = source n T s := by
      simpa only [Finset.toList_toFinset] using range_differences hn T hT hc s.toList
    have hs : span K (D '' G.short B) = source n T s := by
      rw [← Submodule.map_span, hspan, Submodule.map_top, hd]
    refine hs.ge.trans (span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hd ▸ (show D x ∈ LinearMap.range D from ⟨x, rfl⟩), ?_⟩
    simpa only [D, Finset.length_toList] using G.short_differences T hp s.toList hx

end Colmez.TraceKernel
