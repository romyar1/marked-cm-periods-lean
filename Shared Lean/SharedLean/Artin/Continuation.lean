import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear continuation of a family of Dirichlet series

For a fixed point, the parameters whose Dirichlet series admit a
meromorphic continuation regular there form a subspace. Evaluation is
well defined and linear there. A linear extension to the ambient space
handles parameters at poles without imposing any value on them.
-/
noncomputable section
open Filter Topology
namespace SharedLean.Artin
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : ∀ z : ℂ, 1 < z.re → V →ₗ[ℂ] ℂ)

/-- A meromorphic continuation that is regular at the specified point. -/
structure Regular (s : ℂ) (u : V) (f : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic f
  analytic : AnalyticAt ℂ f s
  agrees : ∀ z : ℂ, ∀ hz : 1 < z.re, f z = F z hz u

variable {F} {s : ℂ} {u v : V} {f g : ℂ → ℂ}

theorem Regular.unique (hf : Regular F s u f) (hg : Regular F s u g) : f s = g s := by
  have h : MeromorphicOn (f - g) Set.univ := fun x _ =>
    (hf.meromorphic x).sub (hg.meromorphic x)
  have hz : meromorphicOrderAt (f - g) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have h₂ : 1 < (2 : ℂ).re := by norm_num
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds h₂)] with z h'
    exact sub_eq_zero.mpr ((hf.agrees z h').trans (hg.agrees z h').symm)
  have hs : meromorphicOrderAt (f - g) s = ⊤ := by
    by_contra hn
    exact h.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ _) hn hz
  have he : f - g =ᶠ[𝓝[≠] s] fun _ => 0 := meromorphicOrderAt_eq_top_iff.mp hs
  have hc := (hf.analytic.continuousAt.sub hg.analytic.continuousAt).continuousWithinAt
    (s := ({s}ᶜ : Set ℂ))
  exact sub_eq_zero.mp (tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm))

theorem Regular.add (hf : Regular F s u f) (hg : Regular F s v g) :
    Regular F s (u + v) (f + g) :=
  ⟨hf.meromorphic.add hg.meromorphic, hf.analytic.add hg.analytic,
    fun z hz => by rw [Pi.add_apply, hf.agrees z hz, hg.agrees z hz, map_add]⟩

theorem Regular.smul (hf : Regular F s u f) (a : ℂ) :
    Regular F s (a • u) (a • f) :=
  ⟨hf.meromorphic.const_smul a, analyticAt_const.smul hf.analytic,
    fun z hz => by rw [Pi.smul_apply, hf.agrees z hz, map_smul]⟩

variable (F s)

def regularSpace : Submodule ℂ V where
  carrier := {u | ∃ f, Regular F s u f}
  zero_mem' := ⟨0, fun x => MeromorphicAt.const 0 x, analyticAt_const,
    fun z hz => (map_zero (F z hz)).symm⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  smul_mem' := by
    rintro a u ⟨f, hf⟩
    exact ⟨_, hf.smul a⟩

private theorem representative (u : regularSpace F s) : ∃ f, Regular F s u.val f := u.property

def evaluate : regularSpace F s →ₗ[ℂ] ℂ where
  toFun u := (representative F s u).choose s
  map_add' u v := (representative F s (u + v)).choose_spec.unique
    ((representative F s u).choose_spec.add (representative F s v).choose_spec)
  map_smul' a u := (representative F s (a • u)).choose_spec.unique
    ((representative F s u).choose_spec.smul a)

/-- The extension is used only on the regular subspace. -/
def continuation : V →ₗ[ℂ] ℂ := (evaluate F s).exists_extend.choose

variable {F s}

theorem Regular.value (hf : Regular F s u f) : continuation F s u = f s := by
  let x : regularSpace F s := ⟨u, f, hf⟩
  have h := LinearMap.congr_fun (evaluate F s).exists_extend.choose_spec x
  exact h.trans ((representative F s x).choose_spec.unique hf)

theorem Regular.germ (hf : Regular F s u f) : (fun z => continuation F z u) =ᶠ[𝓝 s] f := by
  filter_upwards [hf.analytic.eventually_analyticAt] with z hz
  exact Regular.value (F := F) (f := f) ⟨hf.meromorphic, hz, hf.agrees⟩

end SharedLean.Artin
