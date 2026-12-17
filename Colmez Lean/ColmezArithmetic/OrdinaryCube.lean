import ColmezArithmetic.OrdinaryLog

/-!
# The Hessian difference in the cube identity

Differentiate the comparisons logarithmically in X and then in Y.
The cube isolates the nonconstant part of the Hessian at Z. Rosati
adjunction computes its constant term up to a difference of eigenvalues.
Inversion similarly isolates twice the first derivatives at zero.
-/

noncomputable section
namespace Colmez.Local.Ordinary

open New MvPowerSeries

variable {σ K : Type} [Field K] [Fintype σ]

def atZ (k : Triple σ) : MvPowerSeries σ K := if k.1 = 2 then X k.2 else 0

omit [Fintype σ] in
theorem atZ_zero (k : Triple σ) : constantCoeff (atZ (K := K) k) = 0 := by
  unfold atZ
  split <;> simp

def restrictZ : MvPowerSeries (Triple σ) K →ₐ[K] MvPowerSeries σ K :=
  substAlgHom (hasSubst_of_constantCoeff_zero atZ_zero)

theorem restrict_pull (a b c : σ → K) (F : MvPowerSeries σ K) :
    restrictZ (pull a b c F) = subst (fun i => C (c i) * X i) F := by
  rw [pull, restrictZ, substAlgHom_apply, substAlgHom_apply,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (linear_zero a b c))
      (hasSubst_of_constantCoeff_zero atZ_zero)]
  congr 1
  funext i
  have hs : HasSubst (atZ (K := K) (σ := σ)) := hasSubst_of_constantCoeff_zero atZ_zero
  simp only [linear, subst_add hs, subst_mul hs, subst_X hs, subst_C]
  simp [atZ]

@[simp] theorem restrict_one (a b : σ → K) (F : MvPowerSeries σ K) :
    restrictZ (pull a b 1 F) = F := by
  rw [restrict_pull]
  simp [subst_self]

@[simp] theorem restrict_zero (a b : σ → K) (F : MvPowerSeries σ K) :
    restrictZ (pull a b 0 F) = C F.constantCoeff := by
  rw [restrict_pull, show (fun i : σ => C ((0 : σ → K) i) * X i) =
     (0 : σ → MvPowerSeries σ K) by ext1; simp, subst_zero_eq_C_constantCoeff]
  simp

variable (U : MvPowerSeries σ K) (V : MvPowerSeries (Triple σ) K)

def Cube : Prop :=
  pull 1 1 1 U * pull 1 0 0 U * pull 0 1 0 U * pull 0 0 1 U =
    V * pull 1 1 0 U * pull 1 0 1 U * pull 0 1 1 U

def Adjunction (a b : σ → K) : Prop :=
  pull a 1 0 U * pull 1 0 0 U * pull 0 b 0 U =
    V * pull 1 b 0 U * pull a 0 0 U * pull 0 1 0 U

def Inversion : Prop := pull (-1) 0 0 U = V * pull 1 0 0 U

variable {U V}

theorem Cube.difference (h : Cube U V) (hu : U.constantCoeff = 1) (hv : V.constantCoeff = 1)
    (i j : σ) :
    hessian U i j = restrictZ (hessian V (0, i) (1, j)) + C (hessian U i j).constantCoeff := by
  unfold Cube at h
  have he := congrArg (fun G => restrictZ (hessian G (0, i) (1, j))) h
  simp (disch := simp [hu, hv]) only [hessian_mul, hessian_pull _ _ _ hu] at he
  simpa using he

theorem Adjunction.origin {a b : σ → K} (h : Adjunction U V a b)
    (hu : U.constantCoeff = 1) (hv : V.constantCoeff = 1) (i j : σ) :
    (a i - b j) * (hessian U i j).constantCoeff = (hessian V (0, i) (1, j)).constantCoeff := by
  unfold Adjunction at h
  have he := congrArg (fun G => constantCoeff (hessian G (0, i) (1, j))) h
  simp (disch := simp [hu, hv]) only [hessian_mul, hessian_pull _ _ _ hu] at he
  simp at he
  rw [sub_mul, sub_eq_iff_eq_add]
  exact he

theorem Inversion.origin (h : Inversion U V) (hu : U.constantCoeff = 1)
    (hv : V.constantCoeff = 1) (i : σ) :
    -(2 : K) * (gradient U i).constantCoeff = (gradient V (0, i)).constantCoeff := by
  unfold Inversion at h
  have he := congrArg (fun G => constantCoeff (gradient G (0, i))) h
  simp (disch := simp [hu, hv]) only [gradient_mul, gradient_pull _ _ _ hu] at he
  simp at he
  rw [show -(2 : K) * (gradient U i).constantCoeff =
    -(gradient U i).constantCoeff - (gradient U i).constantCoeff by ring,
    sub_eq_iff_eq_add]
  exact he

end Colmez.Local.Ordinary
