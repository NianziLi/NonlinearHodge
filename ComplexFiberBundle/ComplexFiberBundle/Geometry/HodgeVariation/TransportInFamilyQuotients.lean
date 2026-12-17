import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs
import ComplexFiberBundle.Geometry.HodgeVariation.SemisimpleCurveForms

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

variable {U B Δ : Type*} [TopologicalSpace U] [TopologicalSpace B]
  {X : B → Type*} [∀ b, TopologicalSpace (X b)]
  {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
  {V : Δ → B → Type*} [∀ d b, TopologicalSpace (V d b)]
  (A : ∀ d b, Atlas (V d b) E (X b) G ι)
  (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
  (H : Charts G Z η) (e : η)
  {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

/-- Smooth bundle types are indexed by d. Their representatives may
vary with the point of the base, with no requirement of a global
simultaneous holomorphic trivialization. -/
abbrev Total := Σ d, SmoothPart (ℂ × Z) (A d) c H e

def totalPlots (N : ComplexBase B) : Plots (Total A c H e) :=
  sumPlots (fun d => smoothPlots (ℂ × Z) (A d) c H e N)

abbrev AtBase (b : B) := Σ d, GoodFiber (ℂ × Z) (A d b) (c b) H e

def atPlots (b : B) : Plots (AtBase A c H e b) :=
  sumPlots (fun d => fiberPlots (ℂ × Z) (A d b) (c b) H e)

def insert (b : B) (t : AtBase A c H e b) : Total A c H e :=
  ⟨t.1,b,t.2⟩

variable (α : ∀ u, X (φ u) ≃ₜ Y u)

local notation "a" => (fun u => Homeomorph.symm (α u))
local notation "A₀" => (fun d u => markedPullbackAtlas (a u) (A d (φ u)))
local notation "c₀" => (fun u => markedCurveCharts (a u) (c (φ u)))
local notation "f" => (fun d => comparison (ℂ × Z) (A d) c H e a)
local notation "g" => (fun u d => fiberMap (ℂ × Z) (A d (φ u)) (c (φ u)) H e (a u))

def pullback : Total A₀ c₀ H e → Total A c H e :=
  Sigma.map id f

def fiberUnion (u : U) : AtBase A₀ c₀ H e u ≃ AtBase A c H e (φ u) :=
  Equiv.sigmaCongrRight (g u)

/-- Disjoint union over all the chosen types. In the topology tested
by families each of these components is open. -/
theorem all_types (h : ComplexBase.Hol M N φ) :
    (∀ D q, totalPlots A₀ c₀ H e M D q →
      totalPlots A c H e N D (fun t => pullback A c H e α (q t))) ∧
    (∀ z, (pullback A c H e α z).1 = z.1 ∧ (pullback A c H e α z).2.1 = φ z.2.1) ∧
    (∀ d, PlotOpen (totalPlots A₀ c₀ H e M) {p | p.1 = d} ∧
          PlotOpen (totalPlots A c H e N) {p | p.1 = d}) ∧
    ∀ u : U, let J := fiberUnion A c H e α u
      (∀ y, pullback A c H e α (insert A₀ c₀ H e u y) = insert A c H e (φ u) (J y)) ∧
      (∀ D q, atPlots A₀ c₀ H e u D q → atPlots A c H e (φ u) D (fun t => J (q t))) ∧
      (∀ D q, atPlots A c H e (φ u) D q → atPlots A₀ c₀ H e u D (fun t => J.symm (q t))) := by
  refine ⟨fun _ _ hq => sumPlots.map f
      (fun d => comparison_hol (ℂ × Z) (A d) c H e a h) hq,
    fun _ => ⟨rfl,rfl⟩,fun d => ⟨sumPlots.component_open d,sumPlots.component_open d⟩,?_⟩
  intro u J
  have hb (d : Δ) := fiberMap_bihol (ℂ × Z) (A d (φ u)) (c (φ u)) H e (a u)
  exact ⟨fun _ => rfl,sumPlots.equiv (g u) (fun d => (hb d).1) (fun d => (hb d).2)⟩

/-- Equip the source family with the transported coordinates c₀. The maps
α identify it with the pullback of the marked family in these charts.
In these coordinates α has expression (u,z) ↦ (u,z) in the pullback
curve. The second projection identifies the total space of the pulled
back principal bundle and preserves the full relative Higgs form.

This works for an arbitrary holomorphic family in place of the universal
marked curve, and in arbitrary genus. We use the geometric quotient
defined by analytic families of stable principal Higgs bundles in
local frames, component by component in the given indexing. The smooth condition is imposed on each fiber. -/
theorem transportInFamilyQuotients
    [FiniteDimensional ℂ Z] [FiniteDimensional ℝ E]
    [T2Space G] [IsTopologicalGroup G] [ConnectedSpace G]
    (hg : ComplexSemisimple H e)
    (h : ComplexBase.Hol M N φ) (hc : RelativeCoordinates N c)
    (D : ∀ b, Charts (X b) (Fin 2 → ℝ) κ)
    (hp : ∀ d b, Principal (A d b) (D b) H) :
    RelativeCoordinates M c₀ ∧
    (∀ d u, Principal (A₀ d u) (markedSurface (a u) (D (φ u))) H) ∧
    (∀ l : Z →ₗ[ℂ] ℂ, (∀ x y, l (tangentBracket H e x y) = 0) → l = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ altForm : AlternatingMap ℝ (Fin 2 → ℝ) ℂ (Fin (2*k)), altForm = 0) ∧
    (∀ d,
      QuotientHol (families (ℂ × Z) (A₀ d) c₀ H e M) (families (ℂ × Z) (A d) c H e N)
        (pull (ℂ × Z) (A d) c H e a) ∧
      QuotientHol (smoothPlots (ℂ × Z) (A₀ d) c₀ H e M) (smoothPlots (ℂ × Z) (A d) c H e N)
        (f d) ∧
      (∀ z, (f d z).1 = φ z.1 ∧
        (f d z).2.val.val =
          (markedClassEquiv (a z.1) (A d (φ z.1)) (c (φ z.1)) H e (ℂ × Z)).symm
            z.2.val.val) ∧
      ∀ u, let b := φ u
        (∀ y, f d (onFiber (ℂ × Z) (A₀ d) c₀ H e u y) =
          onFiber (ℂ × Z) (A d) c H e b (g u d y)) ∧
        (∀ P q, fiberPlots (ℂ × Z) (A₀ d u) (c₀ u) H e P q →
          fiberPlots (ℂ × Z) (A d b) (c b) H e P (fun t => g u d (q t))) ∧
        (∀ P q, fiberPlots (ℂ × Z) (A d b) (c b) H e P q →
          fiberPlots (ℂ × Z) (A₀ d u) (c₀ u) H e P (fun t => (g u d).symm (q t))) ∧
        ∀ y, ((g u d).symm y).val.val =
          markedClassEquiv (a u) (A d b) (c b) H e (ℂ × Z) y.val.val) ∧
    (∀ P q, totalPlots A₀ c₀ H e M P q →
      totalPlots A c H e N P (fun t => pullback A c H e α (q t))) ∧
    (∀ z, (pullback A c H e α z).1 = z.1 ∧ (pullback A c H e α z).2.1 = φ z.2.1) ∧
    (∀ d, PlotOpen (totalPlots A₀ c₀ H e M) {p | p.1 = d} ∧
          PlotOpen (totalPlots A c H e N) {p | p.1 = d}) ∧
    ∀ u : U, let J := fiberUnion A c H e α u
      (∀ y, pullback A c H e α (insert A₀ c₀ H e u y) = insert A c H e (φ u) (J y)) ∧
      (∀ P q, atPlots A₀ c₀ H e u P q → atPlots A c H e (φ u) P (fun t => J (q t))) ∧
      (∀ P q, atPlots A c H e (φ u) P q → atPlots A₀ c₀ H e u P (fun t => J.symm (q t))) := by
  refine ⟨hc.pullback h a, fun d u => markedPullback_principal (a u) (hp d (φ u)),
    (semisimpleCurveForms hg).1,(semisimpleCurveForms hg).2,?_,all_types A c H e α h⟩
  intro d
  obtain ⟨hq,hr,_,hb⟩ := branch (ℂ × Z) (A d) c H e a h
  exact ⟨hq,hr,fun _ => ⟨rfl,rfl⟩,hb⟩

end Marked
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
