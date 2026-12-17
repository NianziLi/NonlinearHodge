import ComplexFiberBundle.Geometry.HodgeVariation.GeometricChartRealization

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

/-- The original open chart maps into the indicated underlying
space. It is the identity lift for the smooth Dolbeault quotient
and chartPoint for the smooth de Rham part. -/
structure ChartFamily (forget : X → Y) (r : Plots Y) where
  stable : ParamStable r
  lift : ∀ C : GeometricChart r, C.D.Pts → X
  agrees : ∀ C z, forget (lift C z) = C.c z
  embed : ∀ C, Topology.IsOpenEmbedding (lift C)
  cover : ∀ x, ∃ C, x ∈ range (lift C)

namespace ChartFamily
variable (A : ChartFamily forget r)

/-- Work separately in every dimension. No connectedness or uniform
dimension of the original family quotient is required. -/
def layer (n : ℕ) : Set X :=
  {x | ∃ C : GeometricChart r, C.D.dim = n ∧ x ∈ range (A.lift C)}

theorem layer_open (n : ℕ) : IsOpen (A.layer n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨C,hC,hx⟩
  exact mem_of_superset ((A.embed C).isOpen_range.mem_nhds hx) fun _ h => ⟨C,hC,h⟩

theorem layer_cover (x : X) : ∃ n, x ∈ A.layer n := by
  obtain ⟨C,hx⟩ := A.cover x
  exact ⟨_,C,rfl,hx⟩

def layerLift {n : ℕ} (C : GeometricChart r) (h : C.D.dim = n) (z : C.D.Pts) :
    ↥(A.layer n) := ⟨_,C,h,mem_range_self z⟩

theorem layer_embed {n : ℕ} (C : GeometricChart r) (h : C.D.dim = n) :
    Topology.IsOpenEmbedding (A.layerLift C h) :=
  Topology.IsOpenEmbedding.of_comp _ (A.layer_open n).isOpenEmbedding_subtypeVal (A.embed C)

def placeEquiv {n : ℕ} (C : GeometricChart r) (h : C.D.dim = n) :
    Coord C.D.dim ≃L[ℂ] Coord n := by
  subst n
  exact ContinuousLinearEquiv.refl ℂ _

theorem place_refl (C : GeometricChart r) : placeEquiv C rfl = ContinuousLinearEquiv.refl ℂ _ :=
  rfl

def pointLift {n : ℕ} (x : ↥(A.layer n)) (C : GeometricChart r)
    (h : C.D.dim = n) (z : C.D.Pts) (hz : A.lift C z = x.val) :
    Center (forget ∘ Subtype.val) r (Coord n) x where
  chart := C
  realize := A.layerLift C h
  geometry := A.agrees C
  embed := A.layer_embed C h
  center := z
  value := Subtype.ext hz
  model := placeEquiv C h

def choice {n : ℕ} (x : ↥(A.layer n)) :
    {C : GeometricChart r // C.D.dim = n ∧ x.val ∈ range (A.lift C)} :=
  ⟨x.property.choose,x.property.choose_spec⟩

def selected {n : ℕ} (x : ↥(A.layer n)) : Center (forget ∘ Subtype.val) r (Coord n) x :=
  let c := A.choice x
  A.pointLift x c.val c.property.1 c.property.2.choose c.property.2.choose_spec

theorem underlying {n : ℕ} (x : ↥(A.layer n)) (z : (A.selected x).chart.D.Pts) :
    ((A.selected x).realize z).val = A.lift (A.selected x).chart z := rfl

def realization (n : ℕ) :
    Realization (X := ↥(A.layer n)) (forget ∘ Subtype.val) r (Coord n) where
  stable := A.stable
  atPoint := A.selected

theorem isManifold (n : ℕ) :
    letI := (A.realization n).charts
    IsManifold 𝓘(ℂ,Coord n) ω ↥(A.layer n) := (A.realization n).manifold

end ChartFamily
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end