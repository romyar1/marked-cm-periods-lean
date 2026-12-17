import ColmezArithmetic.SeesawRow
import Lib.Adelic.AutomorphicForms.BlockPeriods

/-!
# The last pairing in the seesaw

At string length zero the rational Bessel group is the entire rational
group. We apply the compact branching integral to the unrestricted final
coefficient and identify the finite mean by the Petersson formula. The
resulting scalar works for every finite tuple and every test form.

The argument uses the block-period calculation of Axiom Math and follows
the terminal calculation in its `New.UpperBound.Seesaw.SeesawIdentity`,
with an arbitrary CM field, grading, branching matrix and normalization.
-/

noncomputable section

open New New.Grading New.Space New.Seesaw NumberField MeasureTheory Matrix Fintype
open scoped InnerProductSpace

namespace Colmez.Seesaw

variable {E ι X X₀ : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] [Fintype X₀] [DecidableEq X₀]
    {s : ι → ℤˣ} {V : Space E ι s} {N : E} {m : ℕ}

/-- There is no residual string condition in the final period. -/
theorem terminal_bessel (Y : Grading V N X₀ m) (hm : m = 0) (g : G E s) : g ∈ Y.besselGroup := by
  subst m
  rw [Y.mem_besselGroup_iff]
  have hs (i : ι) : ¬ (Y.indexEquiv.symm i).isRight := by
    cases Y.indexEquiv.symm i with
    | inl _ => simp
    | inr j => exact Fin.elim0 j
  exact fun i k _ h ↦ (h.elim (hs i) (hs k)).elim

theorem terminal_rational (Y : Grading V N X₀ m) (hm : m = 0) : Y.ratBessel = V.Γ :=
  inf_eq_left.mpr fun g _ ↦ terminal_bessel Y hm g

/-- The definite subgroup accounts for every adelic point when the
string is empty. The unipotent factor has strictly positive degree. -/
theorem terminal_surjective (Y : Grading V N X₀ m) (hm : m = 0) :
    Function.Surjective Y.inclX := by
  subst m
  have hd (i : ι) : Y.gradeOf i = 0 := by
    unfold gradeOf
    cases Y.indexEquiv.symm i with
    | inl _ => rfl
    | inr j => exact Fin.elim0 j
  intro g
  obtain ⟨n, hn, h, rfl⟩ := Y.exists_unipotent_mul_inclX (terminal_bessel Y rfl g)
  have h1 : n = 1 := by
    apply V.isEmbedding_ratCoordMatrix.injective
    rw [map_one]
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    exact (Y.mem_unipotent.mp hn) i j (by rw [hd, hd]; decide)
  exact ⟨h, by rw [h1, one_mul]⟩

variable [hV : V.IsStd] {σ : ι ⊕ Unit ≃ X} {κ κ₀ : InfinitePlace E → ℕ → ℕ}
    {e e₀ : InfinitePlace E → ℤ} {l : InfinitePlace E → ι → ℤ}
    {A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}

/-- Multiplicity one at the compact group supplies a single scalar before
the choice of either form. The finite restriction is specified pointwise
through the branching matrix, allowing its normalization to vary. -/
theorem terminal_block_period (Y : Grading V N X₀ m) (hm : m = 0)
    (hw : IsHCParam κ₀ e₀ l) (hσ : (1 : X → ℤˣ) ∘ σ = s ⊕ᵥ 1)
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) :
    ∃ C : ℂ, ∀ (x z : V.Form (typeKernel l s)) (ψ : AlgForm X κ e) (F : G E s → ℂ),
      (∀ h, F h = algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1))) →
      (∀ g, A *ᵥ ψ.val (G.blockEmb hσ ((1, g), 1)).2 = c • (V.toAlgForm hw z).val g) →
      (∫ h, F h * star (x h) ∂Y.ratBessel.quotMeasure) = C * ⟪x, z⟫_ℂ := by
  obtain ⟨B, hB⟩ := integral_algFormCoeff_blockEmb V hσ hA t (highestVector κ₀ l)
  refine ⟨B * c * card (WeylIndex ι κ₀), ?_⟩
  intro x z ψ F hF hz
  let L := fun g ↦ gramForm ((V.toAlgForm hw x).val g)
  have hx (a : GInf E s) (g : Gf E ι) :
      star (x.val (a, g)) = L g (conjWeylRep κ₀ e₀ a (highestVector κ₀ l)) := by
    unfold L
    rw [← star_ofAlgForm hV.signs_eq_one, ofAlgForm_toAlgForm]
  let avg := classIntegral stdRatPoints (stdLevel E ι) fun g ↦ L g ((V.toAlgForm hw z).val g)
  have hmain : (∫ h, F h * star (x h) ∂V.quotMeasure) = B * (c * avg) := by
    simp_rw [mul_comm (F _), hF]
    refine (hB ψ (star x.val) 1 L (stdLevel E ι) x.2.conj.toIsAutomorphic hx).trans ?_
    have hrest (g : Gf E ι) :
        L g (A *ᵥ ψ.val (G.blockEmb hσ ((1, g), 1, 1)).2) =
          c * L g ((V.toAlgForm hw z).val g) := by
      exact (congrArg (L g) (hz g)).trans (map_smul (L g) c _)
    simp only [hrest, avg, classIntegral_const_mul]
    simp
  have hinner : ⟪x, z⟫_ℂ = (card (WeylIndex ι κ₀) : ℂ)⁻¹ * avg := by
    have h := integral_mul_eq_classIntegral (φ := V.toAlgForm hw z) hw
      (stdLevel E ι) x.2.conj.toIsAutomorphic L hx
    rw [ofAlgForm_toAlgForm] at h
    exact h.trans (by simp [avg])
  have hn : (card (WeylIndex ι κ₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
  rw [terminal_rational Y hm, hinner]
  exact hmain.trans (by field_simp)


/-- A coefficient on the definite subgroup at the very last step gives
the top pairing of the descent, with no condition on the finite tuple.
The branching identity compares the two finite values before integration. -/
theorem terminal_row_pairing [WeilData E] (R : AnalyticRow E)
    [(R.space (R.len+1)).IsStd] {U : Type*}
    (Y : Grading (R.space (R.len+1)) R.N X₀ (R.len - (R.len+1)))
    {p : InfinitePlace E → R.Y (R.len+1) → ℤ} (hw : IsHCParam κ₀ e₀ p)
    {j : R.Y (R.len+1) ⊕ Unit ≃ X}
    (hj : (1 : X → ℤˣ) ∘ j = R.signs (R.len+1) ⊕ᵥ 1)
    {B : Matrix (WeylIndex (R.Y (R.len+1)) κ₀) (WeylIndex X κ) ℂ}
    (hB : SpansBranchingMaps (fun _ : InfinitePlace E ↦ j) e₀ e B)
    (src : U → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (ψ : (∀ i, Gf E (R.Y i)) → U → AlgForm X κ e)
    (z : (∀ i, Gf E (R.Y i)) → U →
      (R.space (R.len+1)).Form (typeKernel p (R.signs (R.len+1)))) (c : ℂ)
    (hcoeff : ∀ ξ : ∀ i, GInf E (R.signs i), ∃ t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (y : ∀ i, Gf E (R.Y i)) φ h,
      (withSource R (src φ)).unfoldStage ξ y R.len le_rfl Y (Y.inclX h) =
        algFormCoeff 1 t (ψ y φ) (G.blockEmb hj (Y.inclX h, 1)))
    (hz : ∀ y φ g, B *ᵥ (ψ y φ).val (G.blockEmb hj ((1, g), 1)).2 =
      c • ((R.space (R.len+1)).toAlgForm hw (z y φ)).val g) :
    ∃ aTop : (∀ i, GInf E (R.signs i)) → ℂ,
      ∀ (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i)) φ
        (x : (R.space (R.len+1)).Form (typeKernel p (R.signs (R.len+1)))),
      (∫ g, (withSource R (src φ)).unfoldStage ξ y R.len le_rfl Y g *
        star (x g) ∂Y.ratBessel.quotMeasure) = aTop ξ * ⟪x, z y φ⟫_ℂ := by
  have hm : R.len - (R.len+1) = 0 := by omega
  choose t ht using hcoeff
  choose C hC using fun ξ ↦ terminal_block_period Y hm hw hj hB (t ξ) c
  refine ⟨C, fun ξ y φ x ↦ hC ξ x (z y φ) (ψ y φ) _ ?_ (hz y φ)⟩
  intro g
  obtain ⟨h, rfl⟩ := terminal_surjective Y hm g
  exact ht ξ y φ h

end Colmez.Seesaw
