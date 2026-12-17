import ColmezArithmetic.IntrinsicPeriod
import ColmezArithmetic.IntrinsicSign

/-!
# The marked logarithm from the two actual periods and the finite ideals

All algebraic multipliers are allowed. The set defining the logarithm
is a singleton at every mark, and any compatible model gives its value.
The definition involves no Artin value, conductor or component degree.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

def CMModel.Betti.measured {A : CMModel η S} (b : A.Betti)
    (i : Fin A.n) (x y : A.Lˣ) : ℝ :=
  let W := projectedIdeal (splitType η S) (A.τ i)
  let D := fullIdeal (A.τ i)
  let Z := projectedIdeal (splitType η S)ᶜ (dualLabel (A.τ i))
  let e := integralLabel A.φ
  (b.ratio i x y - ((elementLog x + idealLog (W.map e) - idealLog (D.map e)) -
    (-elementLog y - idealLog (Z.map e)))) / 2

omit [IsGalois ℚ K] in
theorem CMModel.Betti.measured_eq {A : CMModel η S} (b : A.Betti)
    (i : Fin A.n) (x y : A.Lˣ) : b.measured i x y = b.markedLog i := by
  simp only [measured,markedLog,ratio_eq,idealLog_map]
  ring

def HasMeasuredPeriod (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) (h : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
    (ι : F →ₐ[ℚ] ℂ) (A : CMModel ι S) (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ),
    A.Compatible ∧ b.IsRational ∧ ι.comp (A.τ i) = τ ∧ h = b.measured i x y

def markedPeriod (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) : ℂ :=
  (sInf {h : ℝ | HasMeasuredPeriod S τ h} : ℝ)

variable {τ : E →ₐ[ℚ] ℂ} {h : ℝ}

theorem HasMeasuredPeriod.degree (hh : HasMeasuredPeriod S τ h) :
    (h : ℂ) = periodFromDegree S τ := by
  obtain ⟨F,_,_,_,ι,A,b,i,x,y,ha,_,rfl,rfl⟩ := hh
  rw [b.measured_eq,periodFromDegree_eq_log A ha b]

theorem unique_measured_period (ht : τ ∈ S.val) : ∃! h, HasMeasuredPeriod S τ h := by
  obtain ⟨A,i,ha,hi,_⟩ := componentHeight_spec ht
  obtain ⟨b,hb⟩ := A.exists_rational_betti ha.1
  have he : (galoisClosureC E).val.comp (A.τ i) = τ := by rw [hi]; rfl
  have hh : HasMeasuredPeriod S τ (b.measured i 1 1) :=
    ⟨galoisClosureC E,inferInstance,inferInstance,inferInstance,(galoisClosureC E).val,A,b,i,1,1,ha,hb,he,rfl⟩
  exact ⟨_,hh,fun _ h => Complex.ofReal_injective (h.degree.trans hh.degree.symm)⟩

theorem markedPeriod_degree (ht : τ ∈ S.val) : markedPeriod S τ = periodFromDegree S τ := by
  obtain ⟨h,hh,hu⟩ := unique_measured_period ht
  have he : {k : ℝ | HasMeasuredPeriod S τ k} = {h} :=
    Set.ext fun k => ⟨hu k,fun hk => (show k = h from hk).symm ▸ hh⟩
  rw [markedPeriod,he,csInf_singleton,hh.degree]

theorem markedPeriod_eq_log (A : CMModel η S) (ha : A.Compatible) (b : A.Betti)
    (i : Fin A.n) : markedPeriod S (η.comp (A.τ i)) = (b.markedLog i : ℂ) :=
  (markedPeriod_degree (A.mark i)).trans (periodFromDegree_eq_log A ha b i)

theorem markedPeriod_eq_measured (A : CMModel η S) (ha : A.Compatible) (b : A.Betti)
    (i : Fin A.n) (x y : A.Lˣ) :
    markedPeriod S (η.comp (A.τ i)) = (b.measured i x y : ℂ) := by
  rw [b.measured_eq,markedPeriod_eq_log A ha b]

theorem markedPeriod_error (A : CMModel η S) (ha : A.Compatible) (i : Fin A.n) :
    A.componentError i = artinZ K 0 (dual (marked (splitType η S) (A.τ i))) -
      markedPeriod S (η.comp (A.τ i)) := by
  rw [markedPeriod_degree (A.mark i),periodFromDegree_at_model A ha,
    CMModel.componentError,CMModel.contribution]
  ring

end Colmez
