import ColmezArithmetic.GoodDistribution
import ColmezArithmetic.GoodSections

/-!
# The square comparison for every integral displacement
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {K I σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {F : MvPowerSeries I K} {Z : I → MvPowerSeries σ K}

omit [Fintype I] in
theorem Admissible.nsmul (hz : Admissible Z) (n : ℕ) : Admissible (n • Z) := by
  induction n with
  | zero => rw [zero_smul]; exact admissible_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hz

theorem difference_nsmul (hf : F.constantCoeff = 1) (hc : Cubical F)
    (hs : SquareLaw F) (hz : Admissible Z) (n : ℕ) :
    Equivalent (difference F (n • Z) Z) (F.subst Z ^ (2*n)) := by
  induction n with
  | zero =>
    rw [zero_smul,difference_zero hf hz,mul_zero,pow_zero]
    exact .refl _
  | succ n ih =>
    rw [succ_nsmul,mul_add,mul_one,pow_add]
    exact (hc.add hf (hz.nsmul n) hz hz).trans (ih.mul (hs.compare hf hz))

theorem multiplication (hf : F.constantCoeff = 1) (hc : Cubical F)
    (hs : SquareLaw F) (hz : Admissible Z) (n : ℕ) :
    Equivalent (F.subst (n • Z)) (F.subst Z ^ (n^2)) := by
  induction n with
  | zero =>
    rw [zero_smul,subst_zero_eq_C_constantCoeff,hf,map_one,map_one,zero_pow (by decide : 2 ≠ 0),
      pow_zero]
    exact .refl _
  | succ n ih =>
    rw [succ_nsmul,← difference_mul hf (hz.nsmul n) hz,
      show (n+1)^2 = 2*n + (n^2 + 1) by ring,pow_add,pow_add,pow_one]
    exact (difference_nsmul hf hc hs hz n).mul (ih.mul (.refl _))

theorem scale_comparison (hf : F.constantCoeff = 1) (hc : Cubical F) (hs : SquareLaw F) (n : ℕ) :
    Equivalent (rescale (fun _ => (n : K)) F) (F ^ (n^2)) := by
  classical
  have hx : Admissible (X : I → MvPowerSeries I K) := by
    refine ⟨fun i => by simp,fun i d => ?_⟩
    rw [coeff_X]; split <;> simp
  have he : (fun _ : I => (n : K)) • (X : I → MvPowerSeries I K) = n • X := by
    funext i
    simp [MvPowerSeries.smul_eq_C_mul,nsmul_eq_mul]
  rw [rescale_eq_subst,he]
  simpa only [subst_self,id_eq] using multiplication hf hc hs hx n

variable {p : ℕ} [Fact p.Prime] {U V : MvPowerSeries I ℂ_[p]}

/-- The theta-group translate is the only displacement comparison still needed. -/
def Displacement (U V : MvPowerSeries I ℂ_[p]) : Prop :=
  ∃ (d : ℕ) (f : MvPowerSeries I (valRingCp p)), p.Coprime d ∧
    rescale (fun _ => (d : ℂ_[p])) V = U ^ (d ^ 2) * seriesToCp f

theorem theta_of_displacement (hf : U.constantCoeff = 1) (hc : Cubical U) (hs : SquareLaw U)
    (hd : Displacement U V) : ThetaCell U V := by
  obtain ⟨d,f,hd,he⟩ := hd
  exact ⟨d,f,hd,he,scale_comparison hf hc hs d⟩

variable {m n : Type} [Fintype m] [Fintype n]

/-- The original sections as products of prime-to-p translates.
Only the theta-group identity is imposed on the individual translates. -/
def DisplacedExpansion (U : MvPowerSeries I ℂ_[p]) (t : I → ℂ_[p])
    (G : MvPowerSeries (I × m × n) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries I ℂ_[p]) (w : Fin k → valRingCp p),
    rescale (fun z => t z.1) G = ∑ j, C (w j : ℂ_[p]) * ∏ c, injectCell c (V j c) ∧
    ∀ j c, Displacement U (V j c)

theorem DisplacedExpansion.sections (hf : U.constantCoeff = 1) (hc : Cubical U)
    (hs : SquareLaw U) {t : I → ℂ_[p]} {G : MvPowerSeries (I × m × n) ℂ_[p]}
    (h : DisplacedExpansion U t G) : SectionExpansion U t G := by
  obtain ⟨k,V,w,he,hV⟩ := h
  exact ⟨k,V,w,he, fun j c => theta_of_displacement hf hc hs (hV j c)⟩

end Colmez.Local.Good
