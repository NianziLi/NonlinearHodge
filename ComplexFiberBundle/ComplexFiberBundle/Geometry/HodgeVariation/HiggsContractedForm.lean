import ComplexFiberBundle.Geometry.HodgeVariation.HiggsContractionGraph

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000


open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {γ : ℂ → Q.Pts} {t : ℂ}

open FamilyParam

variable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))

/-- The contraction, defined by the closure of the moving-frame graph
alone on the open set of points covered by families. -/
theorem cotangent_exists (x : C.D.Pts) (hx : Covered C x) :
    ∃! α : Coord C.D.dim →L[ℂ] ℂ, ∀ v, ((x,v),α v) ∈ closure (contractionTriples pr hc ξ C) := by
  refine ⟨fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val,
    fun v => (contraction_graph pr hc ξ C x hx v _).mpr rfl,?_⟩
  intro α hα
  exact ContinuousLinearMap.ext fun v => (contraction_graph pr hc ξ C x hx v _).mp (hα v)

def contractedForm (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))
    (x : C.D.Pts) (hx : Covered C x) : Coord C.D.dim →L[ℂ] ℂ :=
  Classical.choose (cotangent_exists pr hc ξ C x hx).exists

theorem contractedForm_eq (x : C.D.Pts) (hx : Covered C x) :
    contractedForm pr hc ξ C x hx =
      fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val := by
  apply ContinuousLinearMap.ext
  intro v
  exact (contraction_graph pr hc ξ C x hx v _).mp
    (Classical.choose_spec (cotangent_exists pr hc ξ C x hx).exists v)

theorem continuous_contractedForm :
    Continuous (fun x : {x | Covered C x} => contractedForm pr hc ξ C x.val x.property) := by
  simp only [contractedForm_eq]
  exact (derivative_continuous C _ (fiberHamiltonian_diff pr hc ξ C)).comp continuous_subtype_val

theorem contraction_on_chart (x : C.D.Pts) (hx : Covered C x) :
    HasFDerivAt (chartPull C (fiberHamiltonian pr hc ξ)) (contractedForm pr hc ξ C x hx) x.val ∧
    (∀ v d, ((x,v),d) ∈ contractionTriples pr hc ξ C →
      d = contractedForm pr hc ξ C x hx v) ∧
    ∀ (B : GeometricChart (fixed F A j.e H e)) (y : B.D.Pts) (hy : Covered B y), C.c x = B.c y →
      contractedForm pr hc ξ C x hx =
        (contractedForm pr hc ξ B y hy).comp (fderiv ℂ (C.transition B) x.val) := by
  rw [contractedForm_eq]
  refine ⟨(fiberHamiltonian_holomorphic pr hc ξ C x).1,triple_value pr hc ξ C x,?_⟩
  intro B y hy he
  rw [contractedForm_eq]
  exact (fiberHamiltonian_holomorphic pr hc ξ C x).2 B y he

/-- On a covered chart there is only one continuous one-form agreeing
with the true contractions on families. It is the Hamiltonian differential. -/
theorem unique_chart_form (h : ∀ x, Covered C x) :
    ∃! L : C.D.Pts → Coord C.D.dim →L[ℂ] ℂ, Continuous L ∧
      ∀ x v d, ((x,v),d) ∈ contractionTriples pr hc ξ C → d = L x v := by
  refine ⟨fun x => fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val,
    ⟨derivative_continuous C _ (fiberHamiltonian_diff pr hc ξ C),triple_value pr hc ξ C⟩,?_⟩
  intro L hL
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact (value_of_closure hL.1 hL.2
    ((contraction_graph pr hc ξ C x (h x) v _).mpr rfl)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
