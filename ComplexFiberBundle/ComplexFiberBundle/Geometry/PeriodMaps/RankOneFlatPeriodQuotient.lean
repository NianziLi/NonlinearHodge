import ComplexFiberBundle.Geometry.PeriodMaps.MarkedFlatAtlas

/-! Li–Sheng, Theorem 6.32, rank one.
The target consists of isomorphism classes of holomorphic line bundles
described in horizontal charts. Both the holomorphic structure and the
flat connection are tested on actual total-space families. In the first
test the horizontal transitions are locally holomorphic units from the
base. In the second they are locally constant in every direction. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {S : Type v} [TopologicalSpace S]

/-- An analytic flat bundle comparison in local flat product charts.

The non-linear Gauss–Manin horizontal sections are those admitting
an absolute flat line over the pullback. The linear connection descends
by the two lifting and descent laws in C. The maps on the marked line
fibers are induced by pullback of actual horizontal frames. -/
structure HolomorphicComparison (f : X → S) where
  C : FlatComparison.{u,v,w} f
  localContractions : ∀ s, HasLocalContractions (CurveFiber f s)
  realization : ∀ s : S, ∃ c : ChartedSpace ℂ (CurveFiber f s),
    letI := c
    IsManifold 𝓘(ℂ,ℂ) ∞ (CurveFiber f s) ∧
    ∀ A : AbsoluteLine (CurveFiber f s), A.val.FlatRealization ℂ
  total : (Σ s, Q f s) ≃ (Σ s, FlatFiber f s)
  over : ∀ s p, total ⟨s,p⟩ = ⟨s,C.atlas localContractions s p⟩
  canonical : ∀ (C' : FlatComparison.{u,v,w} f) s,
    C.atlas localContractions s = C'.atlas localContractions s
  loopFormula : ∀ (s : S) (v : V f s) (A : AbsoluteLine (CurveFiber f s)),
    flatClass A = C.atlas localContractions s (reduce v) →
    ∀ (p : C(I,CurveFiber f s)) (hp : p 1 = p 0),
    value (transport A (pathClass p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v (loop p hp))
  productFormula : ∀ s (D : ProductMark f s) (y : ↥D.U) (p : Q f y.val),
    D.flatCoord y (C.atlas localContractions _ p) =
      C.atlas localContractions s (D.quotientCoord y p)
  change : ∀ s t (D : ProductMark f s) (R : ProductMark f t)
    y (hy : y ∈ D.U ∩ R.U) (P : FlatFiber f y),
    D.flatCoord ⟨y,hy.1⟩ P =
      changeAtlas (D.switchMap R y hy) (R.flatCoord ⟨y,hy.2⟩ P)
  flatTransitions : ∀ s t (D : ProductMark f s) (R : ProductMark f t)
    y (hy : y ∈ D.U ∩ R.U),
    ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ D.U ∩ R.U,
      changeAtlas (D.switchMap R z hz) = changeAtlas (D.switchMap R y hy)
  family : ∀ s (D : ProductMark f s) (E : Type w)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u₀ : E → ↥D.U), Continuous u₀ → ∀ (B : Set E), IsOpen B →
    ∀ (P : ∀ t, Q f (u₀ t).val),
    D.holomorphicLines u₀ (fun t => C.atlas localContractions _ (P t)) B ↔
      ∀ x ∈ B, HolTorusAt (fun t => D.quotientCoord (u₀ t) (P t)) x
  relativeConnection : ∀ s (D : ProductMark f s) (E : Type w)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (u₀ : E → ↥D.U)
    (B : Set E) (L : ∀ t, FlatFiber f (u₀ t).val),
    D.holomorphicLines u₀ L B →
    ∃ A : FrameCover (D.domain u₀ B), D.represents u₀ L B A ∧
      A.relativeTests (D.domainProj u₀ B) B
  horizontal : ∀ s (D : ProductMark f s) (E : Type w)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u₀ : E → ↥D.U), Continuous u₀ → ∀ (B : Set E), IsOpen B →
    ∀ (P : ∀ t, Q f (u₀ t).val),
    D.horizontalLines u₀ (fun t => C.atlas localContractions _ (P t)) B ↔
      ∀ x ∈ B, constantAt (fun t => D.quotientCoord (u₀ t) (P t)) x

/-- The integral period quotient with its descended Gauss–Manin
connection is isomorphic to the relative rank-one de Rham bundle. -/
theorem rankOneFlatPeriodQuotient (f : X → S) (family : SmoothProjectiveCurves f)
    (g : ℕ) (hg : 2 ≤ g) (genus : ∀ s : S, HasGenus (CurveFiber f s) g) :
    Nonempty (HolomorphicComparison.{u,v,w} f) := by
  obtain ⟨C⟩ := characterPeriodComparison.{u,v,w} f family g hg genus
  let l := fun s => (fiberGeometry family s).1
  exact ⟨{
    C := C
    localContractions := l
    realization := fun s => (fiberGeometry family s).2
    total := C.totalAtlas l
    over := fun _ _ => rfl
    canonical := C.atlas_unique l
    loopFormula := C.loop_atlas l
    productFormula := fun _ D => C.flat_product D l
    change := fun _ _ D => C.flat_change D l
    flatTransitions := fun _ _ D => C.constant_change D l
    family := fun _ D _ _ _ u₀ hu B ho P => C.analytic_open D u₀ l P hu B ho
    relativeConnection := fun _ D _ _ _ u₀ B L => D.realizeFamily u₀ L B
    horizontal := fun _ D _ _ _ u₀ hu B ho P => C.horizontal_open D u₀ l P hu B ho
  }⟩

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
