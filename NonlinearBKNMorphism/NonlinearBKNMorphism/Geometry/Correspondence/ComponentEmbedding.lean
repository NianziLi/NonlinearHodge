import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy

/-!
# Restriction of a projective embedding to a connected component

A complex manifold is locally connected, so each connected component
inherits the open-submanifold atlas. Its homogeneous representatives are
the restrictions of the original ones. The normalized representatives
in corresponding charts agree as germs, which preserves both analyticity
and injectivity of the differential.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable (Y : ComplexManifold.{u}) (y : Y.carrier)

/-- The connected component is open in the given manifold. -/
def componentOpen : TopologicalSpace.Opens Y.carrier := by
  let _ := NormedSpace.restrictScalars ℝ ℂ Y.model
  let _ := ChartedSpace.locallyConnectedSpace Y.model Y.carrier
  exact ⟨connectedComponent y,isOpen_connectedComponent⟩

/-- The component has the same model as the ambient manifold. -/
def component : ComplexManifold.{u} where
  carrier := componentOpen Y y
  model := Y.model
  smoothAtlas := IsManifold.mk' _ _ _

instance connected_component : ConnectedSpace (component Y y).carrier :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := y))

theorem compact_component [CompactSpace Y.carrier] :
    CompactSpace (component Y y).carrier :=
  isCompact_iff_compactSpace.mp (isClosed_connectedComponent (x := y)).isCompact

/-- Inclusion in the original manifold. -/
def inclusion : ComplexManifold.HolomorphicMap (component Y y) Y where
  toFun := (Subtype.val : componentOpen Y y → Y.carrier)
  holomorphic := (contMDiff_subtype_val (U := componentOpen Y y)
    (I := 𝓘(ℂ,Y.model)) (n := 1)).mdifferentiable one_ne_zero

theorem inclusion_injective : Function.Injective (inclusion Y y) :=
  @Subtype.val_injective Y.carrier (fun x => x ∈ componentOpen Y y)

def center : (component Y y).carrier :=
  (⟨y,mem_connectedComponent⟩ : ↥(connectedComponent y))

@[simp] theorem inclusion_center : inclusion Y y (center Y y) = y := rfl

theorem range_inclusion : range (inclusion Y y) = connectedComponent y := by
  change range (Subtype.val : ↥(connectedComponent y) → Y.carrier) = _
  exact Subtype.range_val

variable {Y} {I : Type} [Fintype I]

/-- The normalized lifts agree on a neighborhood of the chart point.
This comparison does not need continuity of the homogeneous lifts. -/
theorem Coordinates.normalized_component (c : Coordinates Y I) (y : Y.carrier)
    (x : (component Y y).carrier) (U : V I →L[ℂ] ℂ) :
    normalizedChartLift Y.model c.lift U (inclusion Y y x)
      =ᶠ[𝓝 (chartAt Y.model (inclusion Y y x) (inclusion Y y x))]
        normalizedChartLift (component Y y).model (c.lift ∘ inclusion Y y) U x := by
  let z : componentOpen Y y := x
  have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
    (H := Y.model) (componentOpen Y y) (x := z)
  exact h.fun_comp (fun w => (U (c.lift w))⁻¹ • c.lift w)

/-- The induced projective embedding of the connected component. -/
def Coordinates.component (c : Coordinates Y I) (y : Y.carrier) :
    Coordinates (ProjectiveMonodromy.component Y y) I where
  lift := c.lift ∘ inclusion Y y
  nonzero x := c.nonzero _
  separates x x' a h := inclusion_injective Y y (c.separates _ _ a h)
  analytic x U hu := (c.analytic (inclusion Y y x) U hu).congr (c.normalized_component y x U)
  immersion x U hu := by
    have h := c.immersion (inclusion Y y x) U hu
    rw [(c.normalized_component y x U).fderiv_eq] at h
    exact h

@[simp] theorem Coordinates.component_lift (c : Coordinates Y I) (y : Y.carrier)
    (x : (ProjectiveMonodromy.component Y y).carrier) :
    (c.component y).lift x = c.lift (inclusion Y y x) := rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
