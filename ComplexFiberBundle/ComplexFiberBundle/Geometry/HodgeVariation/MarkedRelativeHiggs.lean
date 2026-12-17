import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFiberCharts
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
namespace Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
  {X : B → Type*} [∀ b, TopologicalSpace (X b)]
  {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
  {V : B → Type*} [∀ b, TopologicalSpace (V b)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (A : ∀ b, Atlas (V b) E (X b) G ι)
  (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
  (H : Charts G Z η) (e : η)

abbrev Space := Σ b, Fiber F (A b) (c b) H e

/-- Restrict the relative space to the regular loci of the individual
fibers, as opposed to testing smoothness of the total space. -/
abbrev SmoothPart := Σ b, GoodFiber F (A b) (c b) H e

def inclusion (y : SmoothPart F A c H e) : Space F A c H e :=
  ⟨y.1,y.2.val⟩

/-- A classifying map comes from local principal frames and relative
Higgs fields over the pullback curve, with no universal family on
the quotient assumed. -/
def families (N : ComplexBase B) : Plots (Space F A c H e) := fun D q =>
  N.plots D (fun t => (q t).1) ∧
    represents (D := D) F (fun t => A (q t).1) (fun t => c (q t).1) H e
      (fun t => (q t).2.val)

theorem families_stable (N : ComplexBase B) :
    ParamStable (families F A c H e N) := by
  intro D R q k h hk
  exact ⟨N.stable D R _ k h.1 hk, represents_precomp (D := D) F
    (fun t => A (q t).1) (fun t => c (q t).1) H e (fun t => (q t).2.val) h.2 k hk⟩

theorem families_const (N : ComplexBase B) :
    Descent.Constants (families F A c H e N) := by
  intro D y
  exact ⟨N.const D y.1,fixed_const F (A y.1) (c y.1) H e D y.2⟩

theorem effective_descent (N : ComplexBase B) :
    let r := families F A c H e N
    Descent.Corepresents r (Saturated r) ∧
      ∀ p, Descent.Corepresents r p → Descent.ReducedSpace p → p = Saturated r := by
  exact ⟨Descent.effective (families_stable F A c H e N)
    (families_const F A c H e N), fun _ => Descent.identify (families_const F A c H e N)⟩

def smoothPlots (N : ComplexBase B) : Plots (SmoothPart F A c H e) :=
  inducedPlots (Saturated (families F A c H e N)) (inclusion F A c H e)

def onFiber (b : B) (y : GoodFiber F (A b) (c b) H e) :
    SmoothPart F A c H e := ⟨b,y⟩

/-- Analytic curves in the smooth quotient of a single fiber determine
analytic plots of the total space. No base-change theorem for coarse
spaces is needed. -/
theorem fixed_to_total (N : ComplexBase B) (b : B) (D : Parameter) (q : D.Pts →
    GoodFiber F (A b) (c b) H e) (hq : fiberPlots F (A b) (c b) H e D q) :
    smoothPlots F A c H e N D (fun t => onFiber F A c H e b (q t)) := by
  have hp : ChartPlot (fixed F (A b) (c b) H e) D (fun t => (q t).val) := hq
  apply hp.saturated.mapWith (s := families F A c H e N)
    (fun _ z => (⟨b,z⟩ : Space F A c H e))
  intro Q k hk d hd
  exact ⟨N.const Q b,hd⟩

variable {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}
  (a : ∀ u, Y u ≃ₜ X (φ u))

local notation "A₀" => (fun u => markedPullbackAtlas (a u) (A (φ u)))
local notation "c₀" => (fun u => markedCurveCharts (a u) (c (φ u)))

/-- Pullback along the marked isomorphism on the whole stable quotient. -/
def pull (z : Space F A₀ c₀ H e) : Space F A c H e :=
  ⟨φ z.1,toMarked F (A (φ z.1)) (c (φ z.1)) H e (a z.1) z.2⟩

omit [TopologicalSpace U] [TopologicalSpace B] in
/-- This is exactly the map on gauge classes induced by pullback,
for every representative, including on the ramification locus. -/
theorem pull_value (z : Space F A₀ c₀ H e) :
    (pull F A c H e a z).2.val =
      (markedClassEquiv (a z.1) (A (φ z.1)) (c (φ z.1)) H e F).symm z.2.val := rfl

/-- Over an arbitrary analytic parameter space, the marking changes
the base map, and the original local frames work without change. -/
theorem pull_families (h : ComplexBase.Hol M N φ)
    (D : Parameter) (q : D.Pts → Space F A₀ c₀ H e)
    (hq : families F A₀ c₀ H e M D q) :
    families F A c H e N D (fun t => pull F A c H e a (q t)) := by
  refine ⟨h.map hq.1,?_⟩
  exact (represents_push (D := D) F (fun t => a (q t).1)
    (fun t => A (φ (q t).1)) (fun t => c (φ (q t).1)) H e
    (fun t => (q t).2.val)).mpr hq.2

theorem pull_hol (h : ComplexBase.Hol M N φ) :
    QuotientHol (families F A₀ c₀ H e M) (families F A c H e N) (pull F A c H e a) :=
  quotientHol_of_families _ (pull_families F A c H e a h)

def comparison (z : SmoothPart F A₀ c₀ H e) : SmoothPart F A c H e :=
  ⟨φ z.1,fiberMap F (A (φ z.1)) (c (φ z.1)) H e (a z.1) z.2⟩

theorem comparison_hol (h : ComplexBase.Hol M N φ) :
    ∀ D q, smoothPlots F A₀ c₀ H e M D q →
      smoothPlots F A c H e N D (fun t => comparison F A c H e a (q t)) := by
  intro D q hq
  exact (pull_hol F A c H e a h).2.2 D (fun t => inclusion F A₀ c₀ H e (q t)) hq

theorem comparison_quotient (h : ComplexBase.Hol M N φ) :
    QuotientHol (smoothPlots F A₀ c₀ H e M) (smoothPlots F A c H e N)
      (comparison F A c H e a) :=
  quotientHol_of_families _ (comparison_hol F A c H e a h)

/-- The comparison is the restriction of a holomorphic map on the
ambient analytic quotient and on each single fiber both maps are
holomorphic in ordinary manifold charts. -/
theorem branch (h : ComplexBase.Hol M N φ) :
    QuotientHol (families F A₀ c₀ H e M) (families F A c H e N) (pull F A c H e a) ∧
    QuotientHol (smoothPlots F A₀ c₀ H e M) (smoothPlots F A c H e N)
      (comparison F A c H e a) ∧
    (∀ z, (comparison F A c H e a z).1 = φ z.1 ∧
      inclusion F A c H e (comparison F A c H e a z) =
        pull F A c H e a (inclusion F A₀ c₀ H e z)) ∧
    ∀ u : U,
      let b := φ u
      let f := fiberMap F (A b) (c b) H e (a u)
      (∀ y, comparison F A c H e a (onFiber F A₀ c₀ H e u y) =
        onFiber F A c H e b (f y)) ∧
      (∀ D q, fiberPlots F (A₀ u) (c₀ u) H e D q →
        fiberPlots F (A b) (c b) H e D (fun t => f (q t))) ∧
      (∀ D q, fiberPlots F (A b) (c b) H e D q →
        fiberPlots F (A₀ u) (c₀ u) H e D (fun t => f.symm (q t))) ∧
      ∀ y, (f.symm y).val.val = markedClassEquiv (a u) (A b) (c b) H e F y.val.val := by
  refine ⟨pull_hol F A c H e a h,comparison_quotient F A c H e a h,
    fun _ => ⟨rfl,rfl⟩,?_⟩
  intro u b f
  have hf := fiberMap_bihol F (A (φ u)) (c (φ u)) H e (a u)
  exact ⟨fun _ => rfl,hf.1,hf.2,fun _ => rfl⟩

end Marked
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
