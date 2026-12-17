import ComplexFiberBundle.Geometry.HodgeVariation.HiggsContractedForm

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

namespace FamilyParam

/-- A chart of an analytic orbifold presented by actual families. It
specifies finite holomorphic orbits and quotient topology. It imposes
no lift for any coarse coordinate or velocity. -/
structure OrbitChart {X : Type*} (r : Plots X) (n : ℕ) where
  U : Set (Coord n)
  op : IsOpen U
  w : (openParam U op).Pts → X
  family : r (openParam U op) w
  Γ : Type
  grp : Group Γ
  finite : Finite Γ
  act : Γ → (openParam U op).Pts → (openParam U op).Pts
  identity : letI := grp
             ∀ x, act 1 x = x
  composition : letI := grp
                ∀ g h x, act (g * h) x = act g (act h x)
  hol : ∀ g, ParamHol (openParam U op) (openParam U op) (act g)
  orbits : ∀ x y, w x = w y ↔ ∃ g, act g x = y
  quotient : ∀ V ⊆ range w, PlotOpen r V ↔ IsOpen (w ⁻¹' V)

theorem OrbitChart.open_image {X : Type*} {r : Plots X} {n : ℕ} (O : OrbitChart r n) :
    PlotOpen r (range O.w) := by
  apply (O.quotient _ (Set.Subset.refl _)).mpr
  have he : O.w ⁻¹' range O.w = univ := Set.eq_univ_of_forall fun x => ⟨x,rfl⟩
  rw [he]
  exact isOpen_univ

theorem OrbitChart.covers {X : Type*} {r : Plots X} {C : GeometricChart r}
    (O : OrbitChart r C.D.dim) {x : C.D.Pts} (hx : C.c x ∈ range O.w) :
    Covered C x :=
  covered_of_open_image C O.family O.open_image hx

end FamilyParam

/-- At every smooth coarse coordinate of the same dimension covered
by a genuine orbifold family, including ramification values, the unique
descended contraction is the full Fréchet differential. -/
theorem orbifold_hamiltonian (O : OrbitChart (fixed F A j.e H e) C.D.dim)
    (x : C.D.Pts) (hx : C.c x ∈ range O.w) :
    let α := contractedForm pr hc ξ C x (O.covers (C := C) hx)
    HasFDerivAt (chartPull C (fiberHamiltonian pr hc ξ)) α x.val ∧
    (∀ v d, ((x,v),d) ∈ closure (contractionTriples pr hc ξ C) ↔ d = α v) ∧
    (∀ v d, ((x,v),d) ∈ contractionTriples pr hc ξ C → d = α v) ∧
    x ∈ closure {y | FullAt (P := openParam O.U O.op) C O.w y} ∧
    ∀ (B : GeometricChart (fixed F A j.e H e)) (y : B.D.Pts) (hy : Covered B y), C.c x = B.c y →
      α = (contractedForm pr hc ξ B y hy).comp (fderiv ℂ (C.transition B) x.val) := by
  have hcov := O.covers (C := C) hx
  obtain ⟨hd,hp,he⟩ := contraction_on_chart pr hc ξ C x hcov
  refine ⟨hd,?_,hp,?_,he⟩
  · intro v d
    rw [contractedForm_eq]
    exact contraction_graph pr hc ξ C x hcov v d
  · exact closure_full C (fixed_stable F A j.e H e) O.family x
      ((saturated_preimage_open O.open_image C.saturated).mem_nhds hx)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
