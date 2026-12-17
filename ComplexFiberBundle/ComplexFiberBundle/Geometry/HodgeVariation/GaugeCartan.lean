import ComplexFiberBundle.Geometry.HodgeVariation.GroupStart
import ComplexFiberBundle.Analysis.HarmonicMaps.HeatCompactRealForm

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}


/-- Exactly the compact real form used for harmonic reduction, in
the same group coordinates as the differential quotient. -/
def Cartan (L : ComplexLieChart e) (K : Subgroup G) : Prop :=
  CompactRealFormVelocity (LieCharts.ofComplex e L).manifold K

theorem exists_cartan (L : ComplexLieChart e) (hs : SemisimpleGroup G) :
    ∃ K, Cartan L K := (LieCharts.ofComplex e L).compactVelocity hs

namespace Cartan

def real (L : ComplexLieChart e) (K : Subgroup G) (v : Coord d) : Prop :=
  subgroupVelocity (LieCharts.ofComplex e L).manifold K v

variable (σ : Cartan L K)

def parts (v : Coord d) : Coord d × Coord d := (σ.2 v).choose

theorem parts_spec (v : Coord d) :
    real L K (σ.parts v).1 ∧ real L K (σ.parts v).2 ∧
      v = (σ.parts v).1 + Complex.I • (σ.parts v).2 :=
  (σ.2 v).choose_spec.1

theorem parts_eq {x y : Coord d} (hx : real L K x) (hy : real L K y) :
    σ.parts (x + Complex.I • y) = (x,y) :=
  (σ.2 _).unique (σ.parts_spec _) ⟨hx,hy,rfl⟩

/-- In compact-real-form coordinates the adjoint is minus the
differential of compact conjugation. -/
def adjoint (v : Coord d) : Coord d :=
  -(σ.parts v).1 + Complex.I • (σ.parts v).2

theorem adjoint_apply {x y : Coord d} (hx : real L K x) (hy : real L K y) :
    σ.adjoint (x + Complex.I • y) = -x + Complex.I • y := by
  rw [adjoint,σ.parts_eq hx hy]

theorem unique (f : Coord d → Coord d)
    (h : ∀ x y, real L K x → real L K y → f (x + Complex.I • y) = -x + Complex.I • y) :
    f = σ.adjoint := by
  funext v
  obtain ⟨hx,hy,hv⟩ := σ.parts_spec v
  rw [hv,h _ _ hx hy,σ.adjoint_apply hx hy]

end Cartan

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
