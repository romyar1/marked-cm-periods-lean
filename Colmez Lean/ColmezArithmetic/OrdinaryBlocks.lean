import ColmezArithmetic.OrdinaryChart
import ColmezArithmetic.OrdinaryCube

/-!
# Smooth functions on the three copies in the cube

The three copies use one and the same smooth chart. Restriction to
X = Y = 0 maps the integral pullback ring back to the original one.
-/

noncomputable section
namespace Colmez.Local.SmoothChart

open New MvPowerSeries Ordinary

variable {σ τ σ' τ' : Type} [Fintype τ] [Fintype τ'] {p : ℕ} [Fact p.Prime]
    {u : τ → MvPowerSeries σ ℂ_[p]} {v : τ' → MvPowerSeries σ' ℂ_[p]}
    (hu : ∀ i, (u i).constantCoeff = 0) (hv : ∀ i, (v i).constantCoeff = 0)

theorem substitute (w : σ → MvPowerSeries σ' ℂ_[p]) (hw : HasSubst w)
    (e : τ → MvPowerSeries τ' (valRingCp p)) (he : HasSubst e)
    (hs : ∀ i, subst w (u i) = subst v (seriesToCp (e i)))
    {F : MvPowerSeries σ ℂ_[p]} (hF : F ∈ functions u hu) :
    subst w F ∈ functions v hv := by
  obtain ⟨G, rfl⟩ := (mem_iff u hu).mp hF
  refine (mem_iff v hv).mpr ⟨subst e G, ?_⟩
  unfold seriesToCp
  rw [map_subst he, subst_comp_subst_apply (he.map _) (hasSubst_of_constantCoeff_zero hv),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu) hw]
  simp_rw [hs]

variable [Fintype σ]

def block {R : Type} [CommRing R] (k : Fin 3) (i : σ) : MvPowerSeries (Triple σ) R :=
  X (k, i)

theorem block_subst {R : Type} [CommRing R] (k : Fin 3) :
    HasSubst (block (σ := σ) (R := R) k) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp [block]

def triple (u : τ → MvPowerSeries σ ℂ_[p]) (j : Triple τ) : MvPowerSeries (Triple σ) ℂ_[p] :=
  subst (block j.1) (u j.2)

include hu in
omit [Fintype τ] in
theorem triple_zero (j : Triple τ) : (triple u j).constantCoeff = 0 :=
  (origin_subst _ (fun _ => by simp [block]) _).trans (hu _)

theorem copy (k : Fin 3) {F : MvPowerSeries σ ℂ_[p]} (hF : F ∈ functions u hu) :
    subst (block k) F ∈ functions (triple u) (triple_zero hu) := by
  refine substitute hu (triple_zero hu) _ (block_subst k) (block k) (block_subst k) ?_ hF
  intro i
  simp only [block, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero (triple_zero hu))]
  rfl

theorem triple_derivative (hd : ∀ i j, pderiv j (u i) ∈ functions u hu)
    (i : Triple τ) (j : Triple σ) :
    pderiv j (triple u i) ∈ functions (triple u) (triple_zero hu) := by
  classical
  rw [triple, pderiv_subst (block_subst i.1)]
  refine (functions (triple u) (triple_zero hu)).sum_mem fun t _ => ?_
  apply (functions (triple u) (triple_zero hu)).mul_mem (copy hu i.1 (hd i.2 t))
  rw [block, pderiv_X, Pi.single_apply]
  split <;> simp

theorem restrict (F : MvPowerSeries (Triple σ) ℂ_[p])
    (hF : F ∈ functions (triple u) (triple_zero hu)) :
    restrictZ F ∈ functions u hu := by
  let e (i : Triple τ) : MvPowerSeries τ (valRingCp p) := if i.1 = 2 then X i.2 else 0
  have he : HasSubst e := hasSubst_of_constantCoeff_zero fun i => by
    unfold e
    split <;> simp
  have hw : HasSubst (atZ (σ := σ) (K := ℂ_[p])) := hasSubst_of_constantCoeff_zero atZ_zero
  rw [restrictZ, substAlgHom_apply]
  refine substitute (triple_zero hu) hu _ hw e he ?_ hF
  intro i
  rw [triple, subst_comp_subst_apply (block_subst _) hw]
  by_cases hi : i.1 = 2
  · simp only [block, subst_X hw, atZ, hi, ↓reduceIte, subst_self, id_eq, e,
      seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hu)]
  · have hz : (fun s : σ => subst atZ (block (R := ℂ_[p]) i.1 s)) =
        (0 : σ → MvPowerSeries σ ℂ_[p]) := by
      funext s
      simp only [block, subst_X hw, atZ, hi, ↓reduceIte, Pi.zero_apply]
    rw [hz, subst_zero_of_constantCoeff_zero (hu _)]
    simp only [e, hi, ↓reduceIte, map_zero]
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hu), map_zero]

end Colmez.Local.SmoothChart
