import Colmez.TraceKernel
import Colmez.RankChain
import Colmez.RankBessel
import Mathlib.Tactic.FieldSimp

/-!
# The rank and short-image conclusion of §§4–6

The source is the intersection of all the scalar trace kernels, not an
arbitrary subspace of comparable dimension. The common scalar in the seesaw
identity is used only for a kernel comparison. Every size bound refers to
the vectors entering the arithmetic map itself.
-/

noncomputable section

open Module Submodule
open Colmez.TraceKernel

namespace Colmez.RankSource

variable {V Y Z A ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

/-- Exact equality of the two kernels on the simultaneous source. It is
enough that the lower chain be injective on the principal space. -/
theorem seesaw_ker (P : Submodule ℂ V) (B : V →ₗ[ℂ] Y) (Θ : Y →ₗ[ℂ] Z)
    (C : V →ₗ[ℂ] Z) (S : Submodule ℂ Y)
    (hB : ∀ x ∈ P, B x ∈ S) (hΘ : Set.InjOn Θ S)
    {c : ℂ} (hc : c ≠ 0) (hss : ∀ x ∈ P, Θ (B x) = c • C x) :
    LinearMap.ker (C.domRestrict P) = LinearMap.ker (B.domRestrict P) := by
  ext x
  change C x = 0 ↔ B x = 0
  constructor
  · intro hx
    apply hΘ (hB _ x.property) S.zero_mem
    rw [hss _ x.property, hx, smul_zero, map_zero]
  · intro hx
    have h := hss _ x.property
    rw [hx, map_zero, eq_comm, smul_eq_zero] at h
    exact h.resolve_left hc

/-- Independent images can be selected *from* the specified source set,
without taking linear combinations that could enlarge its entries. -/
theorem select_images [FiniteDimensional ℂ V] (C : V →ₗ[ℂ] Z) (P : Submodule ℂ V)
    (L : Set V) (hL : span ℂ L = P) :
    ∃ x : Fin (finrank ℂ (P.map C)) → V, (∀ i, x i ∈ L) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  classical
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℂ (C '' L)
  -- Smooth automorphic forms at varying levels need not be finite
  -- dimensional. The image of the finite-dimensional source suffices.
  let v : b → LinearMap.range C := fun x ↦
    ⟨x.val, by obtain ⟨y, _, hy⟩ := hb x.property; exact ⟨y, hy⟩⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (LinearMap.range C).subtype hlin
  have hfin := hv.finite
  let _ := Fintype.ofFinite b
  have hcard : Fintype.card b = finrank ℂ (P.map C) := by
    rw [← finrank_span_eq_card hlin]
    have he : Set.range (Subtype.val : b → Z) = b := by ext; simp
    rw [he, hspan, ← Submodule.map_span, hL]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hpre (i : Fin (finrank ℂ (P.map C))) : ∃ x ∈ L, C x = (e i).val :=
    hb (e i).property
  refine ⟨fun i ↦ (hpre i).choose, fun i ↦ (hpre i).choose_spec.1, ?_⟩
  have heq : (fun i ↦ C (hpre i).choose) = Subtype.val ∘ e :=
    funext fun i ↦ (hpre i).choose_spec.2
  rw [heq]
  exact hlin.comp e e.injective

/-- Restricting the map to the source cannot cost more dimensions than
the entire kernel of the original Bessel period. -/
theorem rank_loss [FiniteDimensional ℂ V] (P : Submodule ℂ V)
    (B : V →ₗ[ℂ] Y) (C : V →ₗ[ℂ] Z)
    (hker : LinearMap.ker (C.domRestrict P) = LinearMap.ker (B.domRestrict P)) :
    finrank ℂ P ≤ finrank ℂ (P.map C) + finrank ℂ (LinearMap.ker B) := by
  let f : LinearMap.ker (B.domRestrict P) →ₗ[ℂ] LinearMap.ker B :=
    (P.subtype.comp (LinearMap.ker (B.domRestrict P)).subtype).codRestrict _
      (fun x ↦ x.property)
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker B ↦ z.val) h))
  have hd := (C.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hker] at hd
  exact hd.ge.trans (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hf) _)

/-- The base constant in the short-column estimate before taking the
differences, including the nonconstant total number of marked boxes `H`. -/
def shortBound (D₀ f k H : ℕ) : ℝ := (2 * (D₀ : ℝ) * f * k) ^ (6 * (f * k + H))

/-- Equations (rawrank) and (rawshort) from the Bessel estimate, injective
lower chain, common-scalar identity and the ambient short-column theorem.
Here `n = N - 1`, `s.card = f`, and `H` is the sum of the marked weights. -/
theorem rank_and_short_images [FiniteDimensional ℂ V]
    {n : ℕ} (hn : 0 < n) (T : ι → Module.End ℂ V) (s : Finset ι)
    (hT : ∀ i, T i ^ n = 1) (hc : ∀ i j, Commute (T i) (T j))
    (hfixed : ∀ i ∈ s, n * finrank ℂ (LinearMap.ker (1 - T i)) ≤ finrank ℂ V)
    (G : Gauges V A) (hp : ∀ i, G.preserves (T i)) (D₀ k H : ℕ)
    (hspan : span ℂ (G.short (shortBound D₀ s.card k H)) = ⊤)
    (B : V →ₗ[ℂ] Y) (Θ : Y →ₗ[ℂ] Z) (C : V →ₗ[ℂ] Z) (S : Submodule ℂ Y)
    (b : ℝ) (hb : (finrank ℂ (LinearMap.ker B) : ℝ) ≤ b⁻¹ ^ 12 * finrank ℂ V)
    (hB : ∀ x ∈ source n T s, B x ∈ S) (hΘ : Set.InjOn Θ S)
    {c : ℂ} (hcs : c ≠ 0) (hss : ∀ x ∈ source n T s, Θ (B x) = c • C x) :
    let P := source n T s
    let d := finrank ℂ (P.map C)
    (finrank ℂ P : ℝ) - b⁻¹ ^ 12 * finrank ℂ V ≤ d ∧
    (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V ≤
      (finrank ℂ P : ℝ) - b⁻¹ ^ 12 * finrank ℂ V ∧
    ∃ x : Fin d → V,
      (∀ i, x i ∈ P ∧ x i ∈ G.integral ∧
        ∀ a, G.size a (x i) ^ 2 ≤ 4 ^ s.card * shortBound D₀ s.card k H) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  intro P d
  have hker := seesaw_ker P B Θ C S hB hΘ hcs hss
  have hr : (finrank ℂ P : ℝ) ≤ (d : ℝ) + finrank ℂ (LinearMap.ker B) := by
    exact_mod_cast rank_loss P B C hker
  refine ⟨by linarith, ?_, ?_⟩
  · have hd : (n : ℝ) * finrank ℂ V ≤ n * (finrank ℂ P : ℝ) + s.card * (finrank ℂ V : ℝ) := by
      exact_mod_cast dimension T s (fun i _ ↦ hT i) hfixed
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sub_mul, sub_le_sub_iff_right, sub_mul, one_mul, div_mul_eq_mul_div,
      sub_le_comm, le_div_iff₀ hn']
    linarith
  · exact select_images C P _ (short_span G (by exact_mod_cast hn.ne') T hT hc hp s _ hspan)

end Colmez.RankSource
