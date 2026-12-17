import ColmezArithmetic.SeesawDescent
import ColmezArithmetic.SeesawLattices
import Colmez.SeesawAssembly
import Colmez.RankChain

/-!
# Arithmetic comparison on the adelic row

The level indices bound the number of cosets. A common factor is cleared
only after summing all finite tuples. Petersson testing gives the plain
class sum on the product of the integrated quotients, without assuming a
complete space of smooth forms or level invariance of individual terms.
-/

noncomputable section

open New New.Grading New.Space New.Seesaw MeasureTheory
open scoped InnerProductSpace

namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    (J : ∀ i, Subgroup (Gf E (R.Y i))) [∀ i, IsLevel (J i)]
    (Ω : ∀ i, Finset (Gf E (R.Y i) ⧸ J i))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    {A U Q C : Type*} [AddCommGroup A] [Module ℂ A] [MeasurableSpace Q] [Fintype C]

/-- The full arithmetic comparison for forms obtained from normalized
theta lifts. The inputs specific to split vanishing, local frequency and
the top pairing are separate. No nonvanishing of the normalization,
expansion scalar or tensor is assumed. -/
theorem arithmetic_form_comparison {V D : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D]
    (hΩ : ∀ i, 0 < i → i ≤ R.len → ∀ g : Gf E (R.Y i),
      (g : Gf E (R.Y i) ⧸ J i) ∈ Ω i ↔ g ∈ stdLevel E (R.Y i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (R.space (R.len+1)) R.N X (R.len - (R.len+1)))
    (aTop : (∀ i, GInf E (R.signs i)) → ℂ) (ξ₀ : ∀ i, GInf E (R.signs i))
    (y₀ : ∀ i, Gf E (R.Y i)) (hy : y₀ 0 ∈ stdLevel E (R.Y 0))
    (e : ∀ i, GInf E (R.signs i) → ℂ)
    (hu : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i) (e i) (e (i+1)) (R.datum i))
    (hd : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i).swap
      (star (e (i+1))) (star (e i)) (R.datum i))
    (hfix : ∀ u ∈ J 0, twistedPairWeil (R.char 0) ((1, u), 1) (R.datum 0) = R.datum 0)
    (P : Submodule ℂ V) (B : V →ₗ[ℂ] (R.space 0).Form (e 0))
    (src : V → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hw : ∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (d : (∀ i, Gf E (R.Y i) ⧸ J i) → D)
    (eval : D →ₗ[ℂ] V →ₗ[ℂ] (R.space (R.len+1)).Form (e (R.len+1)))
    (hzero : ∀ φ ∈ P, ∀ z₀ : (R.space 0).Form (star (e 0)), HasLevel z₀ (J 0) →
      (∫ g, z₀ g * B φ g ∂(R.space 0).quotMeasure) =
        rowPeriod (withSource R (src φ)) ξ₀ y₀ 0 (Nat.zero_le _) z₀)
    (htop : ∀ ξ y φ (x : (R.space (R.len+1)).Form (e (R.len+1))),
      (∫ g, (withSource R (src φ)).unfoldStage ξ y R.len le_rfl Ytop g *
        star (x g) ∂Ytop.ratBessel.quotMeasure) = aTop ξ * ⟪x, eval (d (rowClasses R J y)) φ⟫_ℂ)
    {S : Finset (FinPlace E)} {a π β : (𝔸f E)ˣ}
    (hπ : IsSplitSquarefree S R.N π)
    (hspan : ∀ k (hk : k ≤ R.len), (R.grading k hk).SpansLattice a π
      (divStar a ^ ((R.len-k+2) / 2)) β)
    (hv : ∀ k (hk : k ≤ R.len) (w : FinPlace E),
      Valued.v (algebraMap E (𝔸f E) (R.grading k hk).genericConst.val w) =
        Valued.v ((β⁻¹.val * (a.val * star a.val)) w))
    (hfreq : R.FrequencyBound a)
    (hs : ∀ φ ∈ P, (withSource R (src φ)).VanishesAtSplit S)
    (hpos : ∃ φ ∈ P, forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i))
      e (B φ) (R.len+1) ≠ 0)
    {Z : ℕ} (hZ : 0 < Z)
    (hindex : ∀ i, 0 < i → i ≤ R.len → stdLevelIndex (J i) ≤ Z)
    (hpairs : 2 * Fintype.card ι = R.len+1)
    (v : (∀ i, T i) → A) (glue : A →ₗ[ℂ] D) (c₁ : ℂ)
    (coeff : (∀ i, Gf E (R.Y i) ⧸ J i) → ∀ j, T j → ℂ)
    (hloc : ∀ y, OnCut Ω (List.range' 1 R.len) (rowClasses R J y₀) y →
      d y = c₁ • glue (∑ t, (∏ j, coeff y j (t j)) • v t) ∧
      (∀ j t, IsIntegral ℤ ((Z : ℂ) ^ 4 * coeff y j t)) ∧
      ∀ (σ : ℂ →+* ℂ) j, ∑ t, ‖σ (coeff y j t)‖ ≤ 1)
    (act : U → Module.End ℂ D) (p : U → ∀ j, Equiv.Perm (Gf E (R.Y j) ⧸ J j))
    (hp : ∀ u j t, t ∈ Ω j ↔ p u j t ∈ Ω j)
    (hy₀ : ∀ u j, j ∉ List.range' 1 R.len → p u j (rowClasses R J y₀ j) = rowClasses R J y₀ j)
    (hd₀ : ∀ u y, act u (d y) = d (fun j ↦ p u j (y j)))
    (μ : Measure Q) [IsFiniteMeasure μ] (q : Q → C) (rep : C → Q)
    (hq : ∀ c, MeasurableSet {x | q x = c}) (volIndex : ℝ)
    (hmass : ∀ c, volIndex * μ.real {x | q x = c} = 1)
    (K : V → Q → D → (R.space (R.len+1)).Form (e (R.len+1)))
    (hreal : ∀ w φ x, ⟪x, eval w φ⟫_ℂ = volIndex • ∫ g, ⟪x, K φ g w⟫_ℂ ∂μ)
    (hequiv : ∀ φ g, ∃ u, ∀ w, K φ g w = K φ (rep (q g)) (act u w)) :
    ∃ (c : (∀ j, T j) → ℂ) (cₛₛ : ℂ), cₛₛ ≠ 0 ∧
      (∀ t, IsIntegral ℤ (c t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (c t)‖ ≤ (Z : ℝ) ^ (3 * (R.len+1))) ∧
      let w := glue (∑ t, c t • v t)
      (∀ u, act u w = w) ∧ (∀ φ, eval w φ = ∑ r, K φ (rep r) w) ∧
      ∀ φ ∈ P, forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i))
        e (B φ) (R.len+1) = cₛₛ • ∑ r, K φ (rep r) w := by
  have hbounded (φ : V) (hφ : φ ∈ P) : (withSource R (src φ)).Bounded :=
    bounded_of_frequency _ hπ hspan hv hfreq (hs φ hφ)
  obtain ⟨c₀, hcut⟩ := form_cut_identity R J Ω hΩ Ytop aTop ξ₀ y₀ hy e hu hd hfix
    P B src hw hbounded d eval hzero htop
  let l := List.range' 1 R.len
  have hcard (i : ℕ) (hi : i ∈ l) : (Ω i).card ≤ Z := by
    obtain ⟨j, hj, hi₂⟩ := List.mem_range'.mp hi
    have hi₁ : 0 < i := by omega
    have hi' : i ≤ R.len := by omega
    rw [compact_cut_card (hΩ i hi₁ hi')]
    exact hindex i hi₁ hi'
  have hlen : l.length ≤ R.len+1 := by simp [l]
  obtain ⟨c, hc, hbound, hexp⟩ := integral_cut_expansion Ω l (rowClasses R J y₀) hZ hlen
    hcard hpairs d v glue c₁ coeff hloc
  let w := glue (∑ t, c t • v t)
  let c₂ := c₁ * ((Z : ℂ) ^ (2 * (R.len+1)))⁻¹
  have hcomp (φ : V) (hφ : φ ∈ P) :
      forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i)) e (B φ) (R.len+1) =
        (c₀ * c₂) • eval w φ := by
    rw [hcut φ hφ, hexp, map_smul, LinearMap.smul_apply, smul_smul]
  have hne : c₀ * c₂ ≠ 0 := by
    obtain ⟨φ, hφ, hn⟩ := hpos
    intro h
    exact hn (by rw [hcomp φ hφ, h, zero_smul])
  have hinv (u : U) : act u w = w := by
    have h := cutSum_invariant Ω d l (rowClasses R J y₀) (act u) (p u) (hp u) (hy₀ u) (hd₀ u)
    rw [hexp, map_smul] at h
    exact smul_right_injective _ (right_ne_zero_of_mul hne) h
  have hclass (φ : V) : eval w φ = ∑ r, K φ (rep r) w := by
    apply ext_inner_left ℂ
    intro x
    rw [hreal, inner_sum]
    apply integral_class_sum μ q hq volIndex hmass
    intro g
    obtain ⟨u, hu'⟩ := hequiv φ g
    rw [hu', hinv]
  refine ⟨c, _, hne, hc, hbound, hinv, hclass, ?_⟩
  intro φ hφ
  exact (hcomp φ hφ).trans (congrArg (_ • ·) (hclass φ))


section Nonzero

open Module TraceKernel RankChain

variable (e : ∀ i, GInf E (R.signs i) → ℂ)

/-- The unnormalized lift arrows used along the first row of the rank
argument. The auxiliary row index is ignored in this restriction. -/
def formArrow (_i j : ℕ) :
    (R.space j).Form (e j) →ₗ[ℂ] (R.space (j+1)).Form (e (j+1)) :=
  formLift (rowKernel R.space R.char j) (e j) (e (j+1)) (R.datum j)

omit [∀ i, IsLevel (J i)] in
/-- Identify the chain in the rank argument with the actual normalized
lifts in the adelic comparison. -/
theorem weighted_formArrow (j : ℕ) (f₀ : (R.space 0).Form (e 0)) :
    weighted (V := fun _ k ↦ (R.space k).Form (e k)) (formArrow R e)
      (fun i ↦ (stdLevelIndex (J i) : ℂ)) 0 j f₀ =
      forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i)) e f₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [weighted, LinearMap.comp_apply, LinearMap.smul_apply, ih]
    rfl

/-- Supply the nonzero-image input of `arithmetic_form_comparison` on
the simultaneous trace kernel. The injectivity required here is on the
unnormalized first row and can be proved by `forward_injective`. -/
theorem form_chain_nonzero {V F : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    {n : ℕ} (hn : 0 < n) (T₀ : FinPlace E → Module.End ℂ V) (s : Finset (FinPlace E))
    (hT : ∀ i, T₀ i ^ n = 1)
    (coords : FinPlace E → V ≃ₗ[ℂ] (Fin n → F))
    (hcoords : ∀ i ∈ s, ∀ x j, coords i x j = coords i ((T₀ i ^ j.val) x) ⟨0, hn⟩)
    (B : V →ₗ[ℂ] (R.space 0).Form (e 0)) (M : Submodule ℂ ((R.space 0).Form (e 0)))
    (hB : ∀ x ∈ source n T₀ s, B x ∈ M)
    (hinj : Set.InjOn (forward (V := fun _ k ↦ (R.space k).Form (e k))
      (formArrow R e) 0 (R.len+1)) M)
    (b : ℝ) (hb : (finrank ℂ (LinearMap.ker B) : ℝ) ≤ b⁻¹ ^ 12 * finrank ℂ V)
    (hpos : 0 < (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V) :
    ∃ φ ∈ source n T₀ s, forwardForms R.space R.char R.datum
      (fun i ↦ stdLevelIndex (J i)) e (B φ) (R.len+1) ≠ 0 := by
  let w := fun i ↦ (stdLevelIndex (J i) : ℂ)
  have hw (i : ℕ) (_ : i < R.len+1) : w i ≠ 0 :=
    Nat.cast_ne_zero.mpr (isCompact_stdLevel.relIndex_ne_zero (IsLevel.isOpen (K := J i)))
  have hΘ := weighted_injective (V := fun _ k ↦ (R.space k).Form (e k)) (formArrow R e)
    w hw M hinj (LinearEquiv.refl ℂ _)
  obtain ⟨φ, hφ, hne⟩ := lower_nonzero hn T₀ s hT (fun i hi ↦
    fixed_dimension hn (T₀ i) (coords i) (hcoords i hi)) B _ M hB hΘ b hb hpos
  refine ⟨φ, hφ, ?_⟩
  rw [← weighted_formArrow]
  exact hne

end Nonzero

end Colmez.Seesaw
