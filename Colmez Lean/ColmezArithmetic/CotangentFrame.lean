import ColmezArithmetic.CMModel
import SharedLean.CM.PrimePowers
import Lib.CM.Colmez.CyclicLatticeOfCotangent

/-!
# Local cyclicity of the Lie lattice from the cotangent representation

Reduce the Lie lattice at a maximal ideal of the model field. It
suffices that the dual of this reduction be cyclic for the CM action.
The simultaneous prime powers can be taken over the absolute norm of
the maximal ideal, without choosing a prime of the CM field in advance.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Module
open scoped Classical
namespace Colmez
variable {E L ι : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L))

def StableLie : Prop :=
  ∀ (a : 𝓞 E) (v : ι → L), v ∈ M → (fun i => e i a * v i) ∈ M

variable (hs : StableLie e M)
attribute [local instance] Ideal.Quotient.field

def CotangentCyclic (hs : StableLie e M) : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∃ ξ : Module.Dual (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)),
      ⊤ ≤ Submodule.span (𝓞 L ⧸ P) (Set.range fun a : 𝓞 E =>
        ξ ∘ₗ quotAction (fun i => integralLabel (e i)) M hs P a)

theorem cyclic_of_cotangent (hfg : M.FG) (h : CotangentCyclic e M hs)
    (P : Ideal (𝓞 L)) (hp : P.IsMaximal) :
    ∃ m ∈ M, M ≤ Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E =>
      fun i => e i a * m i) ⊔ P • M := by
  have hp0 := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField L)
  let I := Ideal.span {(P.absNorm : 𝓞 E)}
  have hi : I ≠ ⊥ := by
    rw [Ne, show I = _ from rfl, Ideal.span_singleton_eq_bot]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp hp0
  obtain ⟨n,hn,he⟩ := primeDivisors_bound hi
  refine exists_generator_of_dual_cyclic_mod_primes (fun i => integralLabel (e i))
    M hfg hs P (fun w : ↥(primeDivisors I) => w.val) n hn (primeDivisors_coprime hi n) ?_ ?_ ?_
  · intro x hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (he hx)
    exact ⟨P.absNorm,b,by rw [zsmul_eq_mul, Int.cast_natCast, hb],
      by rw [Int.cast_natCast]; exact Ideal.absNorm_mem P⟩
  · intro w
    obtain ⟨hw,hw0⟩ := primeDivisor_maximal hi w.prop
    have := Ring.HasFiniteQuotients.finiteQuotient hw0
    obtain ⟨a,ha⟩ := exists_local_generator hw0
    exact ⟨a,ha n⟩
  · intro _
    obtain ⟨ξ,hξ⟩ := h P hp
    exact ⟨ξ, hξ.trans le_sup_left⟩

theorem frame_of_cotangent [DecidableEq ι] (hfg : M.FG) (h : CotangentCyclic e M hs)
    (hp : ∀ (i : ι) (y : L), Pi.single i y ∈ M ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    CyclicFrame e M :=
  ⟨hs,cyclic_of_cotangent e M hs hfg h,hp⟩

end Colmez
