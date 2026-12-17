import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamCoordinate

/-!
Nonlinear harmonic bundles, Lemma 6.31, line 2841.
This is the fiber differential step for Lemma 6.31. Differentiating the
inverse germs in a Betti marking gives inverse real tangent maps.
The construction of the moduli spaces, markings and Hodge comparison for
an arbitrary curve family is still needed for Theorems 1.16 and 6.32.
-/

open Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace NzLean.DeRham.FiberInverseGerms

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
attribute [local instance] Submersion.underlyingRealManifold

universe u v

variable {S Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} (m : LocalVariation.{u,v} D x)
  (φ : m.V → Y.carrier) (ψ : Y.carrier → m.V)

/-- The two inverse germs give bijectivity independently of the complex
structure intertwining condition. -/
theorem bijective_mfderiv_of_inverse_germs
    (hφ : MDifferentiableAt 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x))
    (hψ : MDifferentiableAt 𝓘(ℝ,Y.model) 𝓘(ℝ,m.V) ψ (φ (m.betti x)))
    (hleft : ψ ∘ φ =ᶠ[𝓝 (m.betti x)] id)
    (hright : φ ∘ ψ =ᶠ[𝓝 (φ (m.betti x))] id) :
    Function.Bijective (mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x)) := by
  have hcenter : ψ (φ (m.betti x)) = m.betti x := (mem_of_mem_nhds hleft :)
  have hφ' : MDifferentiableAt 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ
      (ψ (φ (m.betti x))) := by
    rw [hcenter]
    exact hφ
  have dLeft : mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,m.V) (ψ ∘ φ) (m.betti x) =
      mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,m.V) (id : m.V → m.V) (m.betti x) := by
    apply Filter.EventuallyEq.mfderiv_eq
    exact hleft
  have dRight : mfderiv 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) (φ ∘ ψ) (φ (m.betti x)) =
      mfderiv 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) (id : Y.carrier → Y.carrier)
        (φ (m.betti x)) := by
    apply Filter.EventuallyEq.mfderiv_eq
    exact hright
  rw [mfderiv_id] at dLeft
  rw [mfderiv_id] at dRight
  -- Express the tangent maps in their underlying real model spaces.
  let dφ : m.V → (m.V →L[ℝ] Y.model) :=
    fun z => mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ z
  let dψ : Y.model →L[ℝ] m.V :=
    mfderiv 𝓘(ℝ,Y.model) 𝓘(ℝ,m.V) ψ (φ (m.betti x))
  have linv : Function.LeftInverse dψ (dφ (m.betti x)) := by
    intro z
    exact (mfderiv_comp_apply (m.betti x) hψ hφ z).symm.trans
      (congrArg (fun L : m.V →L[ℝ] m.V => L z) dLeft)
  have rinv : Function.RightInverse dψ (dφ (m.betti x)) := by
    intro w
    have hw : dφ (ψ (φ (m.betti x))) (dψ w) = w :=
      (mfderiv_comp_apply (φ (m.betti x)) hφ' hψ w).symm.trans
        (congrArg (fun L : Y.model →L[ℝ] Y.model => L w) dRight)
    rw [hcenter] at hw
    exact hw
  change Function.Bijective (dφ (m.betti x))
  exact ⟨linv.injective, rinv.surjective⟩

/-- The marked map supplies the actual de Rham fiber coordinate once its
real derivative intertwines the Betti complex structure with multiplication
by the imaginary unit. -/
theorem exists_fiberCoordinate_of_inverse_germs
    (hφ : MDifferentiableAt 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x))
    (hψ : MDifferentiableAt 𝓘(ℝ,Y.model) 𝓘(ℝ,m.V) ψ (φ (m.betti x)))
    (hleft : ψ ∘ φ =ᶠ[𝓝 (m.betti x)] id)
    (hright : φ ∘ ψ =ᶠ[𝓝 (φ (m.betti x))] id)
    (hcomplex : ∀ z : m.V,
      mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x) (m.model.A z) =
        Complex.I • (show Y.model from
          mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x) z)) :
    ∃ c : m.FiberCoordinate Y, c.φ = φ := by
  let c : m.FiberCoordinate Y :=
    { φ := φ
      regular := hφ
      bijective := bijective_mfderiv_of_inverse_germs (Y := Y) m φ ψ hφ hψ hleft hright
      complex := hcomplex }
  exact ⟨c, rfl⟩

end NzLean.DeRham.FiberInverseGerms
