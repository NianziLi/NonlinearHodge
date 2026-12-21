import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalChern

/-!
# Restricting the determinant curvature to a fiber

The Chern form computed in preferred coordinates agrees with the
Levi form of the log determinant in any adapted chart. Passing to
a complex affine slice gives the fiber Ricci form, with the
normalization of Example 3.7.
-/

noncomputable section

namespace NonlinearBKNMorphism.Bochner.Line.Atlas

open Coupling.Global Subfibrations
open scoped Manifold ContDiff

variable {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℂ,A) 1 M]

/-- Every local holomorphic frame computes the same real Chern form. -/
theorem c₁_eq_ddc (L : Atlas A M) {x i : M} (hi : x ∈ L.U i) (a b : A) :
    L.c₁ x ![a,b] = -(4 * Real.pi)⁻¹ * ddc A (L.logWeight i) x ![a,b] := by
  let _ := Graphs.realBaseSmooth A M
  let c := chartAt A x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hp : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target := contMDiffOn_chart_symm
  have h₁ : c.symm (c x) ∈ L.U x := by rw [c.left_inv hx]; exact L.center x
  have h₂ : c.symm (c x) ∈ L.U i := by rw [c.left_inv hx]; exact hi
  obtain ⟨h₃,e⟩ := L.pull_levi c.open_target hp (c.map_source hx) h₁
  obtain ⟨h₄,f⟩ := L.pull_levi c.open_target hp (c.map_source hx) h₂
  have hd (v : A) : D A A c.symm (c x) v = v := by
    simpa only [chart_center] using chart_inverse x x hx v
  have eq := e a b
  rw [L.pull_overlap h₁ h₂ (hp.contMDiffAt (c.open_target.mem_nhds (c.map_source hx)))
    h₃ h₄ a b,f,hd,hd,c.left_inv hx] at eq
  exact congrArg ((-(4 * Real.pi)⁻¹ : ℝ) * ·) ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp eq.symm)

end NonlinearBKNMorphism.Bochner.Line.Atlas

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
  (hD : RealizesDbar P D) (i j k : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open MetricChart Subfibrations Coupling.Global

variable (g : FiberwiseKahlerMetric P)

/-- The local logarithmic determinant of the fiber metric. -/
def logGram (c : ProductChart P E) (y : B × E) : ℝ :=
  Real.log (DetMetric.weight (pairing c g y))

theorem logGram_smooth (c : ProductChart P E) {y : B × E} (hy : y ∈ c.c.target) :
    ContDiffAt ℝ ∞ (logGram g c) y :=
  (DetMetric.weight_smooth (h := pairing c g) (pairing_smooth c g hy)).log
    (DetMetric.weight_pos (hermitian c g hy)).ne'

/-- Ricci divided by 2π, calculated by differentiating in the fiber
variables only. -/
def ricci (c : ProductChart P E) (y : B × E) (a b : E) : ℝ :=
  -(4 * Real.pi)⁻¹ * levi (fun z => logGram g c (y.1,z)) y.2 ![a,b]

theorem ricci_slice (c : ProductChart P E) {y : B × E} (hy : y ∈ c.c.target) (a b : E) :
    ricci g c y a b = -(4 * Real.pi)⁻¹ * levi (logGram g c) y ![(0,a),(0,b)] := by
  let p := fun z : E => (y.1,z)
  have hc : ContDiffAt ℂ ∞ p y.2 := contDiffAt_const.prodMk contDiffAt_id
  have hd (v : E) : fderiv ℝ p y.2 v = (0,v) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (x := y.2) y.1).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) y.2)
    exact DFunLike.congr_fun h.fderiv v
  change -(4 * Real.pi)⁻¹ * levi (logGram g c ∘ p) y.2 ![a,b] = _
  rw [levi_pull (g := p) (logGram_smooth g c hy) hc,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext r
  fin_cases r
  · exact hd a
  · exact hd b

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

/-- The full Chern form in any adapted chart, evaluated on arbitrary
tangent vectors. -/
theorem chern_chart (hi : x ∈ (C.atPoint i).e.source) (v w : B × E) :
    (detAtlas C hC hD g).c₁ x ![v,w] = -(4 * Real.pi)⁻¹ *
      levi (logGram g (C.product hC i)) ((C.atPoint i).e x)
        ![realD (B × E) (B × E) (C.atPoint i).e x v,
          realD (B × E) (B × E) (C.atPoint i).e x w] := by
  let _ := complexAtlasSmooth (B × E) X
  let c := C.atPoint i
  have hc := holomorphic_smoothOn c.e.open_source (g := c.e)
    (fun _ hz => (chart_holomorphic C hD i hz).mdifferentiableWithinAt)
  have hs := c.e.open_source.mem_nhds hi
  have he : (detAtlas C hC hD g).logWeight i =ᶠ[𝓝 x]
      logGram g (C.product hC i) ∘ c.e := Filter.EventuallyEq.rfl
  have hk := logGram_smooth g (C.product hC i) (c.e.map_source hi)
  rw [(detAtlas C hC hD g).c₁_eq_ddc (i := i) hi]
  have h := ddc_local he hk (hc.contMDiffAt hs) ((hC i).contMDiffAt hs)
  change _ * (show (B × E) [⋀^Fin 2]→L[ℝ] ℝ from
    ddc (B × E) ((detAtlas C hC hD g).logWeight i) x) ![v,w] = _
  rw [h, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext r
  fin_cases r <;> rfl

/-- The curvature on the actual vertical tangent is the fiber Ricci form. -/
theorem chern_vertical (hi : x ∈ (C.atPoint i).e.source) (a b : P.T10 x) :
    (detAtlas C hC hD g).c₁ x ![(realRepresentative x a).val,(realRepresentative x b).val] =
      ricci g (C.product hC i) ((C.atPoint i).e x)
        ((C.product hC i).frame hi a) ((C.product hC i).frame hi b) := by
  refine (chern_chart C hC hD i g hi (realRepresentative x a).val
    (realRepresentative x b).val).trans ?_
  rw [total_vertical C hC i hi, total_vertical C hC i hi]
  exact (ricci_slice g (C.product hC i) ((C.atPoint i).e.map_source hi) _ _).symm

/-- The Kähler–Einstein hypothesis on fiber coordinates. -/
def Einstein (l : ℝ) : Prop :=
  ∀ (i : X) (y : B × E), y ∈ (C.atPoint i).e.target → ∀ a b : E,
    ricci g (C.product hC i) y a b = l * omega (C.product hC i) g y a b

theorem chern_restricts {l : ℝ} (h : Einstein C hC g l)
    (x : X) (a b : verticalSpace B E P.f x) :
    (detAtlas C hC hD g).c₁ x ![a.val,b.val] = l * g.omegaRel.form x a b := by
  have hx := C.mem x
  have hh := chern_vertical C hC hD x g hx (graph10 P x a) (graph10 P x b)
  rw [h x _ ((C.atPoint x).e.map_source hx),
    realRepresentative_graph10,realRepresentative_graph10] at hh
  refine hh.trans (congrArg (l * ·) ?_)
  have eq := omega_frame g (C.product hC x) hx (graph10 P x a) (graph10 P x b)
  rw [realRepresentative_graph10,realRepresentative_graph10] at eq
  exact eq

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
