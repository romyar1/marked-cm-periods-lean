import ColmezArithmetic.ChartIndex

/-!
# Separating rows from a diagonal cotangent quotient

Lift the standard generators of the cyclic cotangent summands to rows
of the original chart. A vector killed by the ideal annihilates all
relations. On that space the lifted rows are separating eigenvectors.
-/
noncomputable section
open Matrix
open scoped Classical
namespace Colmez.Generator
variable {R O Ω κ J : Type} [CommRing R] [CommRing O] [Field Ω] [Algebra R Ω]
    [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]
    {I : Ideal O} {m : O → Matrix κ κ R} {w : J → R} {d : J → Ideal R}

omit [Fintype J] [DecidableEq J] in
theorem act_rows (f : (κ → R) →ₗ[R] (∀ j, R ⧸ d j)) {M : Matrix κ κ R}
    (h : ∀ k j, f (M k) j = w j • f (Pi.single k 1) j) (x : κ → R) (j : J) :
    f (x ᵥ* M) j = w j • f x j := by
  have h₁ : x ᵥ* M = ∑ k, x k • M k := by
    ext i
    simp [vecMul,dotProduct]
  have h₂ : ∑ k, x k • Pi.single k (1 : R) = x := by
    ext k
    simp [Pi.single_apply]
  rw [h₁,map_sum,Finset.sum_apply]
  conv_rhs => rw [← h₂,map_sum,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [map_smul,Pi.smul_apply,h]
    exact smul_comm _ _ _

omit [Fintype J] [DecidableEq J] [DecidableEq κ] in
theorem read_rows (f : (κ → R) →ₗ[R] (∀ j, R ⧸ d j))
    (hker : LinearMap.ker f = Submodule.span R (Set.range fun ai : I × κ => m ai.1.val ai.2))
    (v : κ → Ω) (hv : ∀ a ∈ I, (m a).map (algebraMap R Ω) *ᵥ v = 0)
    {x y : κ → R} (he : f x = f y) :
    Fintype.linearCombination R v x = Fintype.linearCombination R v y := by
  have hle : LinearMap.ker f ≤ LinearMap.ker (Fintype.linearCombination R v) := by
    rw [hker]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,i⟩,rfl⟩
    change Fintype.linearCombination R v (m a.val i) = 0
    simpa only [Fintype.linearCombination_apply,Algebra.smul_def,mulVec,dotProduct,
      Matrix.map_apply,Pi.zero_apply] using congrFun (hv a.val a.property) i
  rw [← sub_eq_zero,← map_sub]
  exact hle (LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]))

set_option maxHeartbeats 900000 in
theorem separating (f : (κ → R) →ₗ[R] (∀ j, R ⧸ d j)) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = Submodule.span R (Set.range fun ai : I × κ => m ai.1.val ai.2))
    {a : O} (h : ∀ k j, f (m a k) j = w j • f (Pi.single k 1) j) :
    ∃ G : J → κ → Ω,
      (∀ j v, (∀ b ∈ I, (m b).map (algebraMap R Ω) *ᵥ v = 0) →
        G j ⬝ᵥ ((m a).map (algebraMap R Ω) *ᵥ v) = algebraMap R Ω (w j) * (G j ⬝ᵥ v)) ∧
      ∀ v, (∀ b ∈ I, (m b).map (algebraMap R Ω) *ᵥ v = 0) →
        (∀ j, G j ⬝ᵥ v = 0) → v = 0 := by
  let ρ := algebraMap R Ω
  choose g hg using fun j => hf (Pi.single j 1)
  have read (v : κ → Ω) (x : κ → R) :
      Fintype.linearCombination R v x = (ρ ∘ x) ⬝ᵥ v := by
    simp only [Fintype.linearCombination_apply,Algebra.smul_def,Function.comp_apply,dotProduct,ρ]
  refine ⟨fun j => ρ ∘ g j,fun j v hv => ?_,fun v hv hz => ?_⟩
  · have he : f (g j ᵥ* m a) = f (w j • g j) := by
      ext i
      rw [act_rows f h,map_smul,Pi.smul_apply,hg]
      by_cases hi : i = j
      · subst i
        rfl
      · simp [Pi.single_eq_of_ne hi]
    have hh := read_rows f hker v hv he
    rw [map_smul,read,read,Algebra.smul_def] at hh
    rw [dotProduct_mulVec,show (ρ ∘ g j) ᵥ* (m a).map (algebraMap R Ω) =
      ρ ∘ (g j ᵥ* m a) from funext fun i => (ρ.map_vecMul _ _ i).symm]
    exact hh
  · have hall (x : κ → R) : Fintype.linearCombination R v x = 0 := by
      choose r hr using fun i => Ideal.Quotient.mk_surjective (f x i)
      have he : f x = f (∑ i, r i • g i) := by
        ext j
        rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
        · rw [map_smul,Pi.smul_apply,hg,Pi.single_eq_same,Algebra.smul_def,mul_one]
          exact (hr j).symm
        · intro i _ hi
          simp [hg,Pi.single_eq_of_ne (Ne.symm hi)]
        · simp
      rw [read_rows f hker v hv he,map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul,read,hz,smul_zero]
    funext i
    simpa [Fintype.linearCombination_apply,Pi.single_apply] using hall (Pi.single i 1)

end Colmez.Generator
