import NonlinearBKNMorphism.Analysis.ChernLu.ProjectionTests
import NonlinearBKNMorphism.Analysis.ChernLu.GraphFormula

/-!
# Curvature hypotheses before restricting coordinate domains

The signs refer only to the base and vertical metrics. The tests run over
local unitary coordinates and do not depend on a section or its charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Vanishing.Vector Bochner
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 400000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}

local notation "IW" => 𝓘(ℂ,W)
local notation "IT" => 𝓘(ℂ,E × V)
local notation "ProdChart" => OpenPartialHomeomorph X (E × V)
local notation "T" => Model E
local notation "center" => (fun p : M => chartAt E p p)

/-- A lower bound on the contracted cotangent curvature, in a
local unitary trivialization of the tangent metric. -/
def lowerInFrame (B : Index E → E) (x : E) (J : E → T ≃L[ℂ] T) (μ : ℝ) : Prop :=
  let t := fun v y => realChern J y v
  Frame.LowerBound (fun j k => ∑ i, I * (curv (t (B i)) (t (I • B i))
    (B i) (I • B i) x (axes E j)) k) μ

variable (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

def BaseBound (μ : ℝ) : Prop :=
  ∀ p (J : E → T ≃L[ℂ] T), ContDiffAt ℝ ∞ (op J) (center p) →
    (∀ᶠ y in 𝓝 (center p), ∀ a b, inner ℂ (J y a) (J y b) =
      (tangentMetric Ω hΩ p).pair y a b) →
    lowerInFrame (unitaryFrame Ω hΩ p) (center p) J μ

/-- The Griffiths sign in local unitary trivializations. The curvature
uses the entire tangent space of the total space, including horizontal directions. -/
def signTest (m : VerticalMetric E W f) (_ : M) (e : ProdChart) : Prop :=
  ∀ z ∈ e.target, ∀ J : E × V → V ≃L[ℂ] V, ContDiffAt ℝ ∞ (op J) z →
    (∀ᶠ y in 𝓝 z, ∀ a b, inner ℂ (J y a) (J y b) = evaluate m (e.symm y)
      (mfderiv IT IW e.symm y (0,a)) (mfderiv IT IW e.symm y (0,b))) →
    ∀ r w, 0 ≤ Frame.signedPair (realChern J) z r (I • r) w

variable (U : Windows M)

theorem restrict_raw (p : M) :
    let A := rawMap Ω hΩ p
    let Ω₁ := U.form E Ω
    let H := U.hermitian E hΩ
    let M₁ := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 M := M₁
    rawMap Ω₁ H p = A := by
  have he := restrict_back (E := E) U p
  funext z
  simp only [rawMap,he]
  rfl

theorem restrict_lower {μ : ℝ} (hb : BaseBound Ω hΩ μ) :
    let Ω₁ := U.form E Ω
    let H := U.hermitian E hΩ
    let M₁ := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 M := M₁
    ∀ p, Frame.LowerBound (Graph.cotangent Ω₁ H p) μ := by
  have he := restrict_raw Ω hΩ U
  let Ω₁ := U.form E Ω
  have H := U.hermitian E hΩ
  have M₁ := U.manifold E
  let _ := U.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 M := M₁
  intro _ _ _ p
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  apply hb p (tangent Ω₁ H p) (tangent_smooth Ω₁ H p _ hx)
  refine ((chartAt E p).open_target.eventually_mem hx).mono ?_
  intro y hy a b
  rw [tangent, LocalMetric.gram _ _ _ hy]
  exact congrArg (fun L : T → T →L[ℂ] T =>
    inner ℂ (L (unitary Ω₁ H p y) a) (L (unitary Ω₁ H p y) b)) (he p)

omit [IsManifold 𝓘(ℂ,E) 1 M] in
theorem restrict_sign (m : VerticalMetric E W f)
    (hv : OnProducts W f (signTest (V := V) m)) :
    let ε := evaluate m
    letI := U.charts E
    ∀ C : Slices E W V f s, ∀ n : VerticalMetric E W f, evaluate n = ε →
    ∀ g : Graph E M V, (∀ p, g.domain p = (C.e p).target) →
      (∀ p, (g.metric p).pair = C.pair n p) → g.Nonpositive := by
  have hh := hv.test (s := s) U
  let _ := U.charts E
  intro _ C n hn g hd hp p z hz
  apply hh C p z ((hd p) ▸ hz) (g.fiber p) ((g.metric p).regular (g.opened p) z hz)
  filter_upwards [(g.opened p).mem_nhds hz] with y hy a b
  rw [Graph.fiber,LocalMetric.gram _ _ _ hy,hp,Slices.pair,hn]
  rfl

end NonlinearBKNMorphism.ChernLu.HomChart
