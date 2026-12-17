import ColmezArithmetic.GoodAverage

/-!
# The tangent matrices of the averaged row generators
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse Tate.LeadingCoefficient
open scoped Classical

variable {p h m : ℕ} [Fact p.Prime] {I T : Type} [Fintype T]
    {P : Parameters I T p} {u v : I → ℂ_[p]} {ζ : ℂ_[p]}

def cyclicTangent (d : ℕ → ℕ) (u v : I → ℂ_[p]) (ζ : ℂ_[p])
    (W : Matrix (Fin h) I ℂ_[p]) : Matrix (Coord h d) I ℂ_[p] :=
  Matrix.of fun x i => v i ^ x.2.val *
    (if u i = ζ ^ (p ^ x.1.val) then W x.1 i else 0)

/-- The projected linear generators before iteration of the uniformizer. -/
def averagedRows (P : Parameters I T p) (m : ℕ) (u : I → ℂ_[p]) (ζ : ℂ_[p])
    (W : Matrix (Fin h) T (valRingCp p)) (t : Fin h) : MvPowerSeries I ℂ_[p] :=
  characterAverage m u (ζ ^ (p ^ t.val)) (linComb (W.map (valRingCp p).subtype) P.u t)

variable {W : Matrix (Fin h) T (valRingCp p)}

theorem averagedRows_origin (t : Fin h) :
    (averagedRows P m u ζ W t).constantCoeff = 0 :=
  average_origin (constantCoeff_linComb _ P.zero t)

theorem character_power (hζ : ζ ^ m = 1) (n : ℕ) : (ζ ^ (p ^ n)) ^ m = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,hζ,one_pow]

theorem averagedRows_action (hm : 0 < m) (hu : u ^ (m+1) = u) (hζ : ζ ^ m = 1) (t : Fin h) :
    rescale u (averagedRows P m u ζ W t) =
      C (ζ ^ (p ^ t.val)) * averagedRows P m u ζ W t :=
  average_eigen hm hu (character_power hζ _)

theorem averagedRows_smooth [Fintype I] (hm : 0 < m) (hm' : p.Coprime m)
    (hζ : ζ ^ m = 1) (hu : SmoothAction P u) (t : Fin h) :
    averagedRows P m u ζ W t ∈ P.base.ring := by
  apply average_smooth hm hm' (character_power hζ t.val) hu
  apply P.base.ring.sum_mem
  intro j _
  refine P.base.ring.mul_mem (constant P.u P.zero (mem_valRingCp.mp (W t j).property)) ?_
  exact (mem_iff P.u P.zero).mpr ⟨X j,by simp [seriesToCp,subst_X
    (hasSubst_of_constantCoeff_zero P.zero)]⟩

theorem averagedRows_jac (d : ℕ → ℕ) (hm : 0 < m) (hu : u ^ (m+1) = u) (hζ : ζ ^ m = 1) :
    jac (orbitCoordinates d v (averagedRows P m u ζ W)) =
      cyclicTangent d u v ζ (W.map (valRingCp p).subtype * jac P.u) := by
  ext x i
  rw [jac_apply,orbitCoordinates,coeff_rescale,Finsupp.prod_single_index
    (h := fun j n => (v ^ x.2.val) j ^ n) (pow_zero _),pow_one,Pi.pow_apply,
    averagedRows,average_linear hm hu (character_power hζ _),← jac_linComb]
  rfl

theorem jac_rescale [Fintype I] [DecidableEq I] (r : I → ℂ_[p]) :
    jac (fun i => rescale r (P.u i)) = jac P.u * Matrix.diagonal r := by
  ext t i
  rw [Matrix.mul_diagonal,jac_apply,jac_apply,coeff_rescale,Finsupp.prod_single_index
    (h := fun j n => r j ^ n) (pow_zero _),pow_one,mul_comm]

end Colmez.Local.Good
