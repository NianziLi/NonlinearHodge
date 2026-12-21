import NonlinearBKNMorphism.Examples.Morphisms.NoncompactGraph
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactHiggs
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactRotationAlgebra
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactEuler
import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts

/-!
# Harmonic charts for the punctured-plane suspension

Each preferred flat chart contains the whole fiber through its center.
The metric lift and the real generator have scalar Euler coefficients in
this chart, and the rotation algebra acts on the full fiber. This produces
the local geometric data and the vanishing of all four curvature tensors.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global Coupling.LocalField TopologicalSpace
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

attribute [local instance] chartsTower
attribute [local instance 100] LieRing.ofAssociativeRing

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X" => Source q h₀ h₁
local notation "P" => sourceBundle q h₀ h₁
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "π₀" => projection q h₀ h₁
local notation "g₁" => sourceFiberMetric q h₀ h₁
local notation "m₁" => rotationComoment q h₀ h₁
local notation "H₁" => metricConnection q h₀ h₁
local notation "θ₁" => sourceAlmostHiggs q h₀ h₁
local notation "θ₁bar" => sourceThetaBar q h₀ h₁

def sourceDomain (x : X) : Opens (ℂ × ℂ) :=
  ⟨(chartAt (ℂ × ℂ) x).target,(chartAt (ℂ × ℂ) x).open_target⟩

def sourceFamily (x : X) : ChartFamily (ℂ × ℂ) X (sourceDomain q h₀ h₁ x) Unit where
  p _ := (chartAt (ℂ × ℂ) x).symm
  mem _ := Set.Subset.rfl
  smooth _ := contMDiffOn_chart_symm
  smooth_inv _ := contMDiffOn_chart

private theorem family_covers (x y : X) (hy : π₀ y = π₀ x) :
    (sourceFamily q h₀ h₁ x).Covers y := by
  have hm : y ∈ (chartAt (ℂ × ℂ) x).source := by
    change π₀ y ∈ (sheet (center (π₀ x))).source
    rw [hy]
    exact center_mem _
  exact ⟨(),_,(chartAt _ x).map_source hm,(chartAt _ x).left_inv hm⟩

private def eulerCoeff (U : Opens (ℂ × ℂ)) : ℂ →ₗ[ℝ] (Unit → functions U) where
  toFun c _ := c • coordinate U
  map_add' a b := funext fun _ => add_smul a b _
  map_smul' r a := funext fun _ => smul_assoc r a _

private theorem eulerCoeff_val (U : Opens (ℂ × ℂ)) (c : ℂ) (i : Unit) {t : ℂ × ℂ}
    (ht : t ∈ U) : (eulerCoeff U c i).val t = c * t.2 := by
  change c * (coordinate U).val t = _
  rw [coordinate_val ht]

private def gamma (U : Opens (ℂ × ℂ)) : ℂ →ₗ[ℝ] (Unit → functions U) :=
  (eulerCoeff U).comp (Complex.ofRealCLM.toLinearMap.comp
    (Real.log q • reCLM.toLinearMap))

private def rho (U : Opens (ℂ × ℂ)) : ℂ →ₗ[ℝ] (Unit → functions U) :=
  (eulerCoeff U).comp ((I • Complex.ofRealCLM.toLinearMap).comp
    ((-Real.log q / 2) • imCLM.toLinearMap))

private theorem axis_id (s : Torus) (b : ℂ) : axisCoord s b = b :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,ℂ)) (x := s)) b

private theorem source_family_hol (x : X) (i : Unit) (t : ℂ × ℂ)
    (ht : t ∈ sourceDomain q h₀ h₁ x) (v : ℂ) :
    let p := (sourceFamily q h₀ h₁ x).p i
    D (ℂ × ℂ) (ℂ × ℂ) p t (0,I • v) =
      (Graphs.inducedJ P H₁).J (p t) (D (ℂ × ℂ) (ℂ × ℂ) p t (0,v)) := by
  let c := sourceFamily q h₀ h₁ x
  let p := c.p i
  let y := p t
  let d := D (ℂ × ℂ) (ℂ × ℂ) p t
  let a := D (ℂ × ℂ) (ℂ × ℂ) p.symm y
  have hy : y ∈ (chartAt (ℂ × ℂ) x).source := p.map_source (c.mem i ht)
  obtain ⟨m,hm⟩ := chart_derivative q h₀ h₁ (center (π₀ x)) y hy
  have hA (w : ℂ × ℂ) : a w = (w.1,(q : ℂ)^m * w.2) := hm w
  have hv : a (d (0,v)) = (0,v) := c.dq_dp ht i _
  have hz : (d (0,v)).1 = 0 := congrArg Prod.fst ((hA _).symm.trans hv)
  let z : verticalSpace ℂ ℂ (P).f y :=
    ⟨d (0,v), (projection_derivative q h₀ h₁ ℝ y _).trans hz⟩
  change d (0,I • v) = (Graphs.inducedJ P H₁).J y z.val
  rw [(Graphs.inducedJ P H₁).vertical]
  have he : a (I • d (0,v)) = (0,I • v) := by
    rw [hA] at hv
    rw [hA]
    exact (show ((I • d (0,v)).1,(q : ℂ)^m * (I • d (0,v)).2) =
      I • ((d (0,v)).1,(q : ℂ)^m * (d (0,v)).2) by simp [mul_left_comm]).trans
        ((congrArg (I • ·) hv).trans (by simp))
  rw [← he]
  exact c.dp_dq ht i _

private theorem source_family_horizontal (x : X) (b : ℂ) :
    (sourceFamily q h₀ h₁ x).Related
      (horizontalAxis H₁ (π₀ x) (axisCoord (π₀ x) b)) b (gamma q (sourceDomain q h₀ h₁ x) b) := by
  intro i t ht
  let c := sourceFamily q h₀ h₁ x
  let p := c.p i
  have hy := p.map_source (c.mem i ht)
  rw [axis_id,horizontalAxis,torus_baseAxis]
  have h := liftMetric_chart q h₀ h₁ (center (π₀ x)) (p t) hy b
  change D (ℂ × ℂ) (ℂ × ℂ) p.symm (p t) ((H₁).lift (p t) b) =
    Metric.horizontal q (p.symm (p t)) b at h
  rw [p.left_inv (c.mem i ht)] at h
  change D (ℂ × ℂ) (ℂ × ℂ) p t
    (b,(eulerCoeff (sourceDomain q h₀ h₁ x) (Metric.rate q b : ℂ) i).val t) = _
  rw [eulerCoeff_val _ _ _ ht]
  change D (ℂ × ℂ) (ℂ × ℂ) p t (Metric.horizontal q t b) = _
  rw [← h]
  exact c.dp_dq ht i _

private theorem source_family_generator (x : X) (b : ℂ) :
    (sourceFamily q h₀ h₁ x).Related
      (realGenerator θ₁ θ₁bar (π₀ x) (axisCoord (π₀ x) b)) 0
      (rho q (sourceDomain q h₀ h₁ x) b) := by
  intro i t ht
  let c := sourceFamily q h₀ h₁ x
  let p := c.p i
  let s := -Real.log q / 2 * b.im
  have hy := p.map_source (c.mem i ht)
  rw [axis_id,realGenerator_eq]
  have h := rotation_chart q h₀ h₁ (center (π₀ x)) (p t) hy s
  change D (ℂ × ℂ) (ℂ × ℂ) p.symm (p t) (rotationField q h₀ h₁ s (p t)) =
    (0, Metric.rotation s (p.symm (p t)).2) at h
  rw [p.left_inv (c.mem i ht)] at h
  change D (ℂ × ℂ) (ℂ × ℂ) p t
    (0,(eulerCoeff (sourceDomain q h₀ h₁ x) (I * (s : ℂ)) i).val t) = _
  rw [eulerCoeff_val _ _ _ ht,mul_comm I (s : ℂ)]
  change D (ℂ × ℂ) (ℂ × ℂ) p t (0,Metric.rotation s t.2) = _
  rw [← h]
  exact c.dp_dq ht i _

def sourceGeometricData (x : X) :
    GeometricData g₁ H₁ θ₁ θ₁bar m₁ x (sourceDomain q h₀ h₁ x) Unit where
  charts := sourceFamily q h₀ h₁ x
  covers := family_covers q h₀ h₁ x
  i := ()
  t := chartAt (ℂ × ℂ) x x
  mem := (chartAt _ x).map_source (mem_chart_source _ _)
  point := (chartAt _ x).left_inv (mem_chart_source _ _)
  frame := verticalFrame q h₀ h₁ x
  vertical v := by
    have h := DFunLike.congr_fun (mfderiv_extChartAt_self (I := R₂) (x := x))
      (realVertical P x v).val
    exact h.trans (congrArg Subtype.val (vertical_eq_at q h₀ h₁ x (realVertical P x v))).symm
  hol := source_family_hol q h₀ h₁ x
  Γ := gamma q _
  horizontal := source_family_horizontal q h₀ h₁ x
  R := rho q _
  generator := source_family_generator q h₀ h₁ x
  k := rotationAlgebra q h₀ h₁
  totallyReal := rotationAlgebra_totallyReal q h₀ h₁ (sourceFamily q h₀ h₁ x).Covers
  belongs b := by
    rw [axis_id,realGenerator_eq]
    exact (mem_rotationAlgebra_iff q h₀ h₁ _).mpr ⟨_,fun _ => rfl⟩
  parallel := rotationAlgebra_parallel q h₀ h₁ (π₀ x)
  member := rotationAlgebra_member q h₀ h₁ (π₀ x)
  closed := rotationAlgebra_closed q h₀ h₁ (π₀ x)
  curvature := rotationAlgebra_curvature q h₀ h₁ (π₀ x)
  equivariant := rotationAlgebra_equivariant q h₀ h₁ x (g := g₁)

/-- Full harmonic chart data for the suspended punctured line. -/
def sourceHarmonicCharts :
    HarmonicCharts g₁ H₁ θ₁ θ₁bar (sourceDomain q h₀ h₁) (fun _ => Unit) where
  moment := m₁
  charts := sourceGeometricData q h₀ h₁
  tensors x i t ht a b := by
    refine tensors_of_euler (sourceGeometricData q h₀ h₁ x).data i ht ?_ ?_ a b
    · intro c
      exact ⟨(Metric.rate q c : ℂ), fun _ hy => eulerCoeff_val _ _ i hy⟩
    · intro c
      exact ⟨I * ((-Real.log q / 2 * c.im : ℝ) : ℂ), fun _ hy => eulerCoeff_val _ _ i hy⟩
  vertical := (relativeLaw_iff (source_induces q h₀ h₁)).mpr
    (rotationComoment_hamiltonian q h₀ h₁)
  parallel := rotationComoment_parallel q h₀ h₁
  preserves := source_preserves q h₀ h₁

local notation "q₁" => sourceHarmonicCharts q h₀ h₁

theorem source_conjugate : SmoothConjugateField P θ₁bar := (q₁).conjugate

theorem source_realHiggs : realHiggs P θ₁ = sourceTensor q h₀ h₁ := rfl

theorem source_inducedJ : Graphs.inducedJ P H₁ = sourceJ q h₀ h₁ := by
  have eq {A B : TotalJ P} (h : ∀ x u, A.J x u = B.J x u) : A = B := by
    have e : A.J = B.J := funext fun x => LinearMap.ext (h x)
    cases A
    cases B
    cases e
    rfl
  exact eq (fun x u => (source_induced q h₀ h₁ x u).symm)

theorem source_totalConnection :
    totalConnection P H₁ θ₁ θ₁bar (source_conjugate q h₀ h₁) = connection q h₀ h₁ := by
  have eq {A B : RealConnection ℂ ℂ π₀} (h : ∀ x b, A.lift x b = B.lift x b) : A = B := by
    have e : A.lift = B.lift := funext fun x => LinearMap.ext (h x)
    cases A
    cases B
    cases e
    rfl
  apply eq
  intro x b
  change (show ℂ × ℂ from (H₁).lift x b) + (higgs q h₀ h₁ x b +
    ((0 : ℂ),Metric.U q b (chartAt (ℂ × ℂ) x x))) = _
  rw [← add_assoc]
  exact total_lift q h₀ h₁ x b

theorem source_shifted :
    shiftedHorizontal P H₁ θ₁ θ₁bar (source_conjugate q h₀ h₁) = sourceHorizontal q h₀ h₁ := by
  exact congrArg (realHorizontal P) (source_totalConnection q h₀ h₁)

private theorem coefficient_center (M : X → Coupling.TwoForm ℂ) (x : X) (a b : ℂ) :
    Coupling.Global.coefficients π₀ M (π₀ x) x ![a,b] = M x ![a,b] := by
  let d := D ℂ ℂ (chartAt ℂ (π₀ x)).symm (chartAt ℂ (π₀ x) (π₀ x))
  have he : d ∘ ![a,b] = ![a,b] := by
    funext i
    exact torus_baseAxis (π₀ x) (![a,b] i) (π₀ x)
  exact congrArg (M x) he

private theorem represented_zero (M : X → Coupling.TwoForm ℂ)
    (h : (m₁).Represents H₁ M) (x : X) (a b : ℂ) : M x ![a,b] = 0 := by
  have e := (h (π₀ x) a b x (mem_chart_source _ _)).2.trans
    ((rotationComoment_represents q h₀ h₁ (π₀ x) a b x (mem_chart_source _ _)).2.symm)
  exact (coefficient_center q h₀ h₁ M x a b).symm.trans e

/-- The curvature potential of the harmonic presentation vanishes by the
Hamiltonian representation of the actual flat metric connection. -/
theorem source_potential (x : X) (a b : ℂ) :
    realPotential (q₁).presentation x ![a,b] = 0 :=
  represented_zero q h₀ h₁ (realPotential (q₁).presentation) (q₁).action.represents x a b

/-- The canonical coupling form is exactly the form descended from the
Euclidean area in a unitary frame. -/
theorem source_coupling : (q₁).coupling = omega q h₀ h₁ := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha]
  let v : ℂ × ℂ := a 0
  let w : ℂ × ℂ := a 1
  change val (couplingTwo g₁ H₁ (realPotential (q₁).presentation)) x ![v,w] =
    Metric.omegaX q (chartAt (ℂ × ℂ) x x) ![v,w]
  refine (couplingTwo_eval g₁ H₁ (realPotential (q₁).presentation) x v w).trans ?_
  rw [source_potential, sub_zero]
  let p := chartAt (ℂ × ℂ) x x
  let a₀ (u : ℂ × ℂ) : ℂ × ℂ := u - Metric.horizontal q p u.1
  have h (u : ℂ × ℂ) : (verticalProjection H₁ x u).val = a₀ u := by
    change u - (show ℂ × ℂ from (H₁).lift x (mfderiv R₂ 𝓘(ℝ,ℂ) π₀ x u)) = _
    rw [projection_derivative q h₀ h₁ ℝ]
    rfl
  have e := (source_induces q h₀ h₁).restricts x (verticalProjection H₁ x v)
    (verticalProjection H₁ x w)
  refine e.symm.trans ?_
  change Metric.omegaX q p ![(verticalProjection H₁ x v).val,
    (verticalProjection H₁ x w).val] = Metric.omegaX q p ![v,w]
  erw [h,h]
  rw [Metric.omegaX_apply,Metric.omegaX_apply]
  have hz (u : ℂ × ℂ) : Metric.vertical q p (a₀ u) = Metric.vertical q p u := by
    simp [a₀,Metric.vertical,Metric.horizontal,Metric.H,Metric.rate,HarmonicMetric.RankOne.coeff]
  rw [hz,hz]

theorem source_corrected : Corrected (q₁).presentation (omega q h₀ h₁) 0 := by
  rw [← source_coupling]
  exact (q₁).corrected

end NonlinearBKNMorphism.GraphDegree.Noncompact
