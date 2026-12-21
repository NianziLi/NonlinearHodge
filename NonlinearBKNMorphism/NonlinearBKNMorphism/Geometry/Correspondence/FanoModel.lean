import NonlinearBKNMorphism.Geometry.Correspondence.FanoDeterminant
import NonlinearBKNMorphism.Geometry.HarmonicMetric.MomentVolume

/-!
# Transfer of the Einstein equation from a fixed model fiber

A holomorphic parameter of a fiber can be composed with a local
holomorphic isometry to the reference manifold. Its metric coefficients
are then exactly those entering the vertical determinant.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance transferRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance transferRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance transferComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

namespace VerticalDet

open Subfibrations Graphs MetricChart
open NonlinearHodge.PaperGeometry

local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)
local notation "IX" => 𝓘(ℝ,B × E)

/-- Einstein equation on the model manifold. The test parameters are
holomorphic coordinate germs with nonsingular derivative. -/
def ModelEinstein (M : Y → E → E → ℂ) (l : ℝ) : Prop :=
  ∀ (φ : E → Y) (z : E), (∀ᶠ w in 𝓝 z, MDifferentiableAt IC IC φ w) →
    Function.Injective (D E E φ z) →
    ∀ a b : E, -(4 * Real.pi)⁻¹ * levi
      (fun w => Real.log (DetMetric.weight
        (fun u v => M (φ w) (D E E φ w u) (D E E φ w v)))) z ![a,b] =
          l * (M (φ z) (D E E φ z a) (D E E φ z b)).im

/-- Local smooth fiberwise charts in the fixed model. Only the
differential in vertical directions needs to preserve complex structures. -/
def ModelIsometries (g : FiberwiseKahlerMetric P) (M : Y → E → E → ℂ) : Prop :=
  ∀ x : X, ∃ f : X → Y, ∀ᶠ y in 𝓝 x,
    MDifferentiableAt IX IE f y ∧
    (∀ v : verticalSpace B E P.f y,
      D (B × E) E f y (P.J y v).val = Complex.I • D (B × E) E f y v.val) ∧
    ∀ v w : verticalSpace B E P.f y,
      g.omegaRel.form y v w =
        (M (f y) (D (B × E) E f y v.val) (D (B × E) E f y w.val)).im

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [T2Space Y]
    [SecondCountableTopology Y] [IsManifold IE ∞ Y] in
private theorem hol_of_real {φ : E → Y} {z : E} (hr : MDifferentiableAt IE IE φ z)
    (h : ∀ u : E, D E E φ z (Complex.I • u) = Complex.I • D E E φ z u) :
    MDifferentiableAt IC IC φ z := by
  have d := ((mdifferentiableAt_iff φ z).mp hr).2
  rw [modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at d
  let k := (chartAt E (φ z)) ∘ φ ∘ (chartAt E z).symm
  have hk : DifferentiableAt ℝ k (chartAt E z z) := d
  have hc : DifferentiableAt ℂ k (chartAt E z z) := by
    apply differentiableAt_complex_of_real hk
    intro a
    specialize h a
    unfold D mfderiv at h
    rw [ite_eq_left hr,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ] at h
    exact h
  refine (mdifferentiableAt_iff φ z).mpr ⟨hr.continuousAt,?_⟩
  rw [modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ]
  exact hc

variable {g : FiberwiseKahlerMetric P} {M : Y → E → E → ℂ}
    (hI : ∀ y a b, M y a (Complex.I • b) = Complex.I * M y a b)

omit [FiniteDimensional ℂ E] in
include hI in
private theorem transfer_slice (c : ProductChart P E) {t : B} {z : E}
    (hz : (t,z) ∈ c.c.target) {f : X → Y}
    (hf : MDifferentiableAt IX IE f (slice c t z))
    (hc : ∀ v : verticalSpace B E P.f (slice c t z),
      D (B × E) E f (slice c t z) (P.J _ v).val =
        Complex.I • D (B × E) E f (slice c t z) v.val)
    (hm : ∀ v w : verticalSpace B E P.f (slice c t z),
      g.omegaRel.form _ v w = (M (f (slice c t z)) (D (B × E) E f (slice c t z) v.val)
        (D (B × E) E f (slice c t z) w.val)).im) :
    let φ := f ∘ slice c t
    MDifferentiableAt IC IC φ z ∧
      ∀ a b, pairing c g (t,z) a b = M (φ z) (D E E φ z a) (D E E φ z b) := by
  let φ := f ∘ slice c t
  have hs := (slice_smooth c hz).mdifferentiableAt (by simp)
  have de (v : E) : D E E φ z v =
      D (B × E) E f (slice c t z) (back c hz v).val := by
    rw [← slice_back c hz]
    exact DFunLike.congr_fun (mfderiv_comp z hf hs) v
  have di (v : E) : D E E φ z (Complex.I • v) = Complex.I • D E E φ z v := by
    rw [de,de,back_complex]
    exact hc _
  have eq (a b : E) : omega c g (t,z) a b =
      (M (φ z) (D E E φ z a) (D E E φ z b)).im := by
    rw [de,de,omega_eq c g hz]
    exact hm _ _
  refine ⟨hol_of_real (hf.comp z hs) di,?_⟩
  intro a b
  refine Complex.ext ?_ (eq a b)
  change omega c g (t,z) a (Complex.I • b) =
    (M (φ z) (D E E φ z a) (D E E φ z b)).re
  rw [eq,di,hI]
  simp

include hI in
theorem einstein_of_isometries {d : QuotientDbar P}
    (C : BaseCover (dolbeaultJ P d)) (hC : C.toCover.Smooth)
    (hz : ∀ y v, M y 0 v = 0)
    (h : ModelIsometries g M) {l : ℝ} (ke : ModelEinstein M l) :
    Einstein C hC g l := by
  rintro i ⟨t,z⟩ htarget a b
  let c := C.product hC i
  have ht : (t,z) ∈ c.c.target := htarget
  obtain ⟨f,hf⟩ := h (slice c t z)
  let φ := f ∘ slice c t
  have he : ∀ᶠ w in 𝓝 z, MDifferentiableAt IC IC φ w ∧
      ∀ u v, pairing c g (t,w) u v = M (φ w) (D E E φ w u) (D E E φ w v) := by
    have hs : ContinuousAt (fun w : E => (t,w)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hs.eventually (c.c.open_target.eventually_mem ht),
      (slice_smooth c ht).continuousAt.eventually hf] with w hw hh
    exact transfer_slice hI c hw hh.1 hh.2.1 hh.2.2
  have eq := he.self_of_nhds.2
  have hi : Function.Injective (D E E φ z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hp : 0 < (pairing c g (t,z) v v).re := (hermitian c g ht).pos v hne
    rw [eq,hv,hz] at hp
    exact (lt_irrefl 0 hp)
  have hl : (fun w => logGram g c (t,w)) =ᶠ[𝓝 z] fun w =>
      Real.log (DetMetric.weight (fun u v => M (φ w) (D E E φ w u) (D E E φ w v))) := by
    filter_upwards [he] with w hw
    exact congrArg (Real.log ∘ DetMetric.weight) (funext fun u => funext (hw.2 u))
  exact (congrArg (fun F : E [⋀^Fin 2]→L[ℝ] ℝ => -(4 * Real.pi)⁻¹ * F ![a,b])
    (levi_congr hl)).trans ((ke φ z (he.mono fun _ hw => hw.1) hi a b).trans
      (congrArg (fun r : ℂ => l * r.im) (eq a b).symm))

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
