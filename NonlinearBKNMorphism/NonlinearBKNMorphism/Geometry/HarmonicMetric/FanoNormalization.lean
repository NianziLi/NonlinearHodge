import NonlinearBKNMorphism.Geometry.HarmonicMetric.GeneratorDensity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BracketTransport
import NonlinearBKNMorphism.Geometry.HarmonicMetric.CurvaturePair

/-!
# Normalization of the comoment on the curvature

After writing the real curvature as a single bracket, equivariance fixes
its Hamiltonian value. On an Einstein fiber this same value is the
infinitesimal determinant action divided by the Einstein constant and
the Chern normalization factor.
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
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (i : X)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Coupling Coupling.Global Graphs.Hamiltonian MetricChart

local instance normDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  {R κ : X → Type*} [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
  (c : (x : X) → Presentation g H θ θbar x F (L x) (R x) (κ x))
  (par : ∀ x, LocalParallel c x)
  {Ω : Subfibrations.TwoForm (B × E) X}
  (ind : Induces g H (fun x => bilinear (val Ω x)))
  (sm : Subfibrations.SmoothTwo Ω) (cl : Subfibrations.ClosedTwo Ω)

local notation "Q" => C.product hC i

open VectorField

omit [FiniteDimensional ℂ E] in
private theorem at_generator (v : B) :
    generatorCoeff C hC i θ θbar (axisCoord (P.f i) v) ((C.atPoint i).e i) =
      (Q).frame (C.mem i) ((c i).ev ((2:ℝ) • ((c i).U v).val)) := by
  let q := Q
  have hi := C.mem i
  have h : Linearization.baseD q.d.symm (q.c i).1 (axisCoord (P.f i) v) = v := by
    rw [← direction_eq C hC i v,(q.over i hi).2]
    exact q.base_left (q.over i hi).1 v
  have aux (t : X) (ht : t ∈ q.c.source) (e : t = i) :
      (2:ℝ) • q.frame ht (Graphs.Hamiltonian.intrinsic θ θbar t v) =
      q.frame hi ((c i).ev ((2:ℝ) • ((c i).U v).val)) := by
    subst t
    rw [intrinsic_ev c,two_smul,two_smul,map_add,map_add]
  rw [generatorCoeff_eq C hC i θ θbar ((C.atPoint i).e.map_source hi)]
  erw [h]
  exact aux _ _ (q.c.left_inv hi)

local notation "G" => generatorCoeff C hC i θ θbar

omit [FiniteDimensional ℂ E] in
theorem potential_pair (h : (c i).FullEquations)
    (hc : ∀ a ∈ (c i).k, ∀ b ∈ (c i).k, ⁅a,b⁆ ∈ (c i).k) (v w : B) :
    realPotential c i ![v,w] = omega Q g ((C.atPoint i).e i)
      (G (axisCoord (P.f i) (Complex.I • v)) ((C.atPoint i).e i))
      (G (axisCoord (P.f i) (Complex.I • w)) ((C.atPoint i).e i)) := by
  let p := c i
  let Z := fun a : B => (2:ℝ) • (p.U (Complex.I • a)).val
  have mem (a : B) : Z a ∈ p.k := p.k.smul_mem _ (p.U _).property
  have rep (r : P.T10 i) : Graphs.realVertical P i r = realRepresentative i r := by
    apply Subtype.ext
    exact congrArg (fun q : P.T10 i => vr q.val) (graph10_representative i r).symm
  change p.μ ⁅real p.A p.D v,real p.A p.D w⁆ = _
  rw [p.curvature_generators h hc,p.mu_on _ (p.closed _ (mem v) _ (mem w)),
    p.equivariant _ (mem v) _ (mem w),rep,rep,at_generator C hC i c,at_generator C hC i c]
  exact (omega_frame g Q (C.mem i) (p.ev (Z v)) (p.ev (Z w))).symm

include par ind sm cl in
theorem normalized_potential (A : AlmostConnection P)
    (hb : SmoothConjugateField P θbar)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    {l : ℝ} (hl : 0 < l) (ke : Einstein C hC g l)
    (h : (c i).FullEquations)
    (hc : ∀ a ∈ (c i).k, ∀ b ∈ (c i).k, ⁅a,b⁆ ∈ (c i).k)
    (v w : B)
    (hbr : curvature (horizontal C hC i A) (direction (P := P) i v) (direction (P := P) i w)
      =ᶠ[𝓝 ((C.atPoint i).e i)] vbracket (G (axisCoord (P.f i) (Complex.I • v)))
        (G (axisCoord (P.f i) (Complex.I • w)))) :
    realPotential c i ![v,w] = l⁻¹ * ((4 * Real.pi)⁻¹ * curvatureAction C hC g A i v w) := by
  let y := (C.atPoint i).e i
  have hy := (C.atPoint i).e.map_source (C.mem i)
  let T := fun a : B => G (axisCoord (P.f i) (Complex.I • a))
  have ht (a : B) : PreservesVolume (logGram g Q) (T a) y :=
    generator_volume C hC i c par ind sm cl hb hθ hU hy _
  have e : curvatureAction C hC g A i v w =
      determinantAction (logGram g Q) (vbracket (T v) (T w)) y := by
    unfold curvatureAction determinantAction
    rw [hbr.self_of_nhds,hbr.fderiv_eq]
  have hr := ke i y hy (T v y) (T w y)
  rw [ricci_slice g Q hy] at hr
  rw [potential_pair C hC i c h hc v w,e,
    PreservesVolume.bracket (logGram_smooth g Q hy) (ht v) (ht w),mul_neg,← neg_mul,hr,
    inv_mul_cancel_left₀ hl.ne']

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
