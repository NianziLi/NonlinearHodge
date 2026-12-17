import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinSurfaceOrbitProduct
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units

/-! # Local products on the actual space of surface generator tuples -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u₁ u₂ u₃ u₄

private theorem solutionProductGerm_fields_cast
    {X : Type u₁} {G : Type u₃} {U : Type u₄}
    [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace U] [Zero G] [Zero U]
    {solution : X → Prop} {act : G × X → X} {x y : X} (h : x = y)
    (P : HitchinSlice.SolutionProductGerm (U := U) act solution x) :
    let Q := (h ▸ P : HitchinSlice.SolutionProductGerm (U := U) act solution y)
    Q.coordinates = P.coordinates ∧ Q.sectionMap = P.sectionMap := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem rechartSolutionProduct
    {X : Type u₁} {E : Type u₂} {G : Type u₃} {U : Type u₄}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace U]
    [Zero G] [Zero U]
    {sol : X → Prop} {coordSol : E → Prop}
    {act : G × X → X} {coordAct : G × E → E}
    (e : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ e.source)
    (P : HitchinSlice.SolutionProductGerm (U := U) coordAct coordSol (e x))
    (solutionChart : ∀ᶠ v in 𝓝 (e x), coordSol v ↔ sol (e.symm v))
    (actionChart : ∀ᶠ p : G × E in 𝓝 ((0 : G),e x),
      e.symm (coordAct p) = act (p.1,e.symm p.2))
    (actContinuous : ContinuousAt coordAct ((0 : G),e x)) (actZero : coordAct (0,e x) = e x) :
    ∃ Q : HitchinSlice.SolutionProductGerm (U := U) act sol x,
      Q.coordinates = P.coordinates ∘ e ∧ Q.sectionMap = e.symm ∘ P.sectionMap := by
  have hy := e.map_source hx
  have toNear : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt hx
  have coordNear : Tendsto (P.coordinates ∘ e) (𝓝 x) (𝓝 ((0,0) : G × U)) := by
    have h := P.coordinates_continuous.self_of_nhds.tendsto.comp toNear
    simpa only [P.coordinates_at] using h
  have sectionNear : Tendsto P.sectionMap (𝓝 (0 : U)) (𝓝 (e x)) := by
    simpa only [P.section_at] using P.section_continuous.self_of_nhds.tendsto
  have paramNear : Tendsto (fun q : G × U => (q.1,P.sectionMap q.2))
      (𝓝 ((0,0) : G × U)) (𝓝 ((0 : G),e x)) :=
    continuousAt_fst.tendsto.prodMk_nhds (sectionNear.comp continuousAt_snd.tendsto)
  have actionNear : Tendsto (fun q : G × U => coordAct (q.1,P.sectionMap q.2))
      (𝓝 ((0,0) : G × U)) (𝓝 (e x)) := by
    have h := actContinuous.tendsto.comp paramNear
    rwa [actZero] at h
  refine ⟨{ coordinates := P.coordinates ∘ e
            sectionMap := e.symm ∘ P.sectionMap
            coordinates_at := P.coordinates_at
            section_at := by rw [Function.comp_apply,P.section_at,e.left_inv hx]
            coordinates_continuous := ?_
            section_continuous := ?_
            covers := ?_
            parametrizes := ?_ },rfl,rfl⟩
  · filter_upwards [toNear.eventually P.coordinates_continuous,e.open_source.mem_nhds hx] with z hp he
    exact hp.comp (e.continuousAt he)
  · filter_upwards [P.section_continuous, sectionNear.eventually (e.open_target.mem_nhds hy)]
      with u hp he
    exact (e.continuousAt_symm he).comp hp
  · filter_upwards [e.open_source.mem_nhds hx, toNear.eventually solutionChart,
      toNear.eventually P.covers, (paramNear.comp coordNear).eventually actionChart]
      with z hs hsol hcover hact hz
    have hcoord : coordSol (e z) := hsol.mpr ((e.left_inv hs).symm ▸ hz)
    change e.symm (coordAct ((P.coordinates (e z)).1,P.sectionMap (P.coordinates (e z)).2)) =
      act ((P.coordinates (e z)).1,e.symm (P.sectionMap (P.coordinates (e z)).2)) at hact
    change act ((P.coordinates (e z)).1,e.symm (P.sectionMap (P.coordinates (e z)).2)) = z
    rw [← hact,hcover hcoord,e.left_inv hs]
  · filter_upwards [paramNear.eventually actionChart, P.parametrizes,
      actionNear.eventually solutionChart, actionNear.eventually (e.open_target.mem_nhds hy)]
      with q hact hparam hsol htarget
    change sol (act (q.1,e.symm (P.sectionMap q.2))) ∧
      P.coordinates (e (act (q.1,e.symm (P.sectionMap q.2)))) = q
    rw [← hact,e.right_inv htarget]
    exact ⟨hsol.mp hparam.1,hparam.2⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}

set_option backward.isDefEq.respectTransparency false

/-- The representation equations in the topology of actual group tuples. -/
def representedTupleSolution (g : ℕ) (H : Subgroup Aˣ) (u : Fin g × Bool → H) : Prop :=
  Weil.handleWord u (List.finRange g) = 1

/-- Pointwise conjugation in the represented group. -/
def conjugateTuple (p : H × (Fin g × Bool → H)) (j : Fin g × Bool) : H :=
  MulAut.conj p.1 (p.2 j)

private def rightTranslation {Q : Type*} [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
    (a : Q) : Q ≃ₜ Q where
  toFun x := x * a⁻¹
  invFun x := x * a
  left_inv _ := inv_mul_cancel_right _ _
  right_inv _ := mul_inv_cancel_right _ _
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

/-- The product of the identity chart translated to each generator. -/
def representedGeneratorChart (u : Fin g × Bool → H) (e : OpenPartialHomeomorph H L) :
    OpenPartialHomeomorph (Fin g × Bool → H) (Fin g × Bool → L) :=
  OpenPartialHomeomorph.pi (fun j => (rightTranslation (u j)).transOpenPartialHomeomorph e)

/-- Right-translated logarithm coordinates of a tuple of actual generator values. -/
def logarithmicGeneratorTuple (chart : MatrixGroupExponentialChart H L)
    (ρ : Weil.SurfaceGroup g →* H) (z : Fin g × Bool → H) (j : Fin g × Bool) : L :=
  chart.coordinate (↑((z j * (ρ (PresentedGroup.of j))⁻¹ : H).val) : A)

set_option maxHeartbeats 800000 in
/-- Transport the smooth solution product to the topology on actual
generator tuples, keeping track of its coordinates and section. -/
theorem representedTuples_solutionProductGerm_of_product_with_section
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv ρ).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0
      (((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp S.subtypeL)) :
    ∃ Q : HitchinSlice.SolutionProductGerm (U := ↥S)
      (fun p => conjugateTuple (representedExponential expMem p.1,p.2))
      (representedTupleSolution g H) (fun j => ρ (PresentedGroup.of j)),
      Q.coordinates = P.coordinates ∘ logarithmicGeneratorTuple chart ρ ∧
      Q.sectionMap = fun s j => representedExponential expMem (P.sectionMap s j) * ρ (PresentedGroup.of j) := by
  obtain ⟨groupChart,oneSource,zeroChart,forward,backward⟩ := chart.exists_groupPartialHomeomorph expMem
  let u := fun j => ρ (PresentedGroup.of j)
  let e := representedGeneratorChart u groupChart
  have invChart (v : Fin g × Bool → L) (j : Fin g × Bool) :
      e.symm v j = representedExponential expMem (v j) * u j := by
    change groupChart.symm (v j) * u j = _
    rw [congrFun backward (v j)]
  have source : u ∈ e.source := by
    intro j _
    change u j * (u j)⁻¹ ∈ groupChart.source
    rwa [mul_inv_cancel]
  have center : e u = 0 := by
    funext j
    change groupChart (u j * (u j)⁻¹) = 0
    rw [mul_inv_cancel,zeroChart]
  have solutionChart (v : Fin g × Bool → L) : surfaceSolution ρ v ↔
      representedTupleSolution g H (e.symm v) := by
    have val : H.subtype ∘ e.symm v = exponentialGenerators L (fun j => (u j).val) v := by
      funext j
      change (e.symm v j).val = _
      rw [invChart]
      rfl
    have word : (Weil.handleWord (e.symm v) (List.finRange g)).val =
        Weil.handleWord (exponentialGenerators L (fun j => (u j).val) v) (List.finRange g) := by
      rw [show (Weil.handleWord (e.symm v) (List.finRange g)).val =
        H.subtype (Weil.handleWord (e.symm v) (List.finRange g)) from rfl, Weil.map_handleWord,val]
    exact ⟨fun h => Subtype.ext (word.trans h),fun h => word.symm.trans (congrArg Subtype.val h)⟩
  have actionChart : ∀ᶠ p : L × (Fin g × Bool → L) in 𝓝 (0,0),
      e.symm (conjugationInGeneratorChart chart ρ p) =
        conjugateTuple (representedExponential expMem p.1,e.symm p.2) := by
    filter_upwards [eventually_exponentialGenerators_conjugationInGeneratorChart chart ρ expMem]
      with p hp
    funext j
    apply Subtype.ext
    rw [invChart]
    change exponentialGenerators L (fun j => (u j).val) (conjugationInGeneratorChart chart ρ p) j =
      exponentialUnit p.1.val * (e.symm p.2 j).val * (exponentialUnit p.1.val)⁻¹
    rw [hp j,invChart]
    simp only [conjugatedGenerator, representedExponential, Subgroup.coe_mul, u, mul_assoc]
  have actionZero : conjugationInGeneratorChart chart ρ 0 = 0 :=
    (eventually_conjugationInGeneratorChart_zero chart ρ).self_of_nhds
  let germ0 : HitchinSlice.SolutionProductGerm (U := ↥S) (conjugationInGeneratorChart chart ρ)
      (surfaceSolution ρ) 0 :=
    { coordinates := P.coordinates
      sectionMap := P.sectionMap
      coordinates_at := P.coordinates_at
      section_at := P.section_at
      coordinates_continuous := ((P.coordinates_smooth.of_le
        (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h => h.continuousAt
      section_continuous := ((P.section_smooth.of_le
        (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h => h.continuousAt
      covers := P.covers
      parametrizes := P.parametrizes }
  let germ : HitchinSlice.SolutionProductGerm (conjugationInGeneratorChart chart ρ)
      (surfaceSolution ρ) (e u) := center.symm ▸ germ0
  have nearAction : ∀ᶠ p : L × (Fin g × Bool → L) in 𝓝 (0,e u),
      e.symm (conjugationInGeneratorChart chart ρ p) =
        conjugateTuple (representedExponential expMem p.1,e.symm p.2) := by
    rwa [center]
  have actCont : ContinuousAt (conjugationInGeneratorChart chart ρ) (0,e u) := by
    rw [center]
    exact (contDiffAt_conjugationInGeneratorChart chart ρ).continuousAt
  have actAt : conjugationInGeneratorChart chart ρ (0,e u) = e u := by
    rwa [center]
  obtain ⟨Q,hQ,hSection⟩ := rechartSolutionProduct
    (act := fun p => conjugateTuple (representedExponential expMem p.1,p.2)) e u source germ
    (Eventually.of_forall solutionChart) nearAction actCont actAt
  have germCoordinates : germ.coordinates = P.coordinates := by
    exact (solutionProductGerm_fields_cast center.symm germ0).1
  have chartCoordinates : (e : (Fin g × Bool → H) → (Fin g × Bool → L)) =
      logarithmicGeneratorTuple chart ρ := by
    funext z j
    change groupChart (z j * (u j)⁻¹) = _
    rw [congrFun forward]
    rfl
  refine ⟨Q,by rw [hQ,germCoordinates,chartCoordinates],?_⟩
  have eq : germ.sectionMap = P.sectionMap := (solutionProductGerm_fields_cast center.symm germ0).2
  rw [hSection,eq]
  funext s j
  exact invChart (P.sectionMap s) j

set_option maxHeartbeats 800000 in
/-- Transport the smooth solution product to the topology on actual
generator tuples, keeping track of its coordinate map. -/
theorem representedTuples_solutionProductGerm_of_product
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv ρ).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0
      (((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp S.subtypeL)) :
    ∃ Q : HitchinSlice.SolutionProductGerm (U := ↥S)
      (fun p => conjugateTuple (representedExponential expMem p.1,p.2))
      (representedTupleSolution g H) (fun j => ρ (PresentedGroup.of j)),
      Q.coordinates = P.coordinates ∘ logarithmicGeneratorTuple chart ρ := by
  obtain ⟨Q,hQ,_⟩ := representedTuples_solutionProductGerm_of_product_with_section chart ρ inv expMem P
  exact ⟨Q,hQ⟩

/-- A regular surface representation admits a solution product in the
topology of the actual group. -/
theorem representedTuples_solutionProductGerm
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn H L inv a x) (matrixAdjointOn H L inv a y) =
      pairing x y)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    let K := (surfaceRelationCLM H L inv ρ).ker
    ∃ S : Submodule ℝ K, Nonempty (HitchinSlice.SolutionProductGerm (U := ↥S)
      (fun p => conjugateTuple (representedExponential expMem p.1,p.2))
      (representedTupleSolution g H) (fun j => ρ (PresentedGroup.of j))) := by
  obtain ⟨S,⟨P⟩⟩ := surfaceRepresentation_solutionProduct chart ρ inv expMem pairing preserves centralizer
  obtain ⟨Q,_⟩ := representedTuples_solutionProductGerm_of_product chart ρ inv expMem P
  exact ⟨S,⟨Q⟩⟩

/-- The representation space with the topology induced by the
chosen finite list of generator values. -/
abbrev RepresentedSurface (g : ℕ) (H : Subgroup Aˣ) :=
  Subtype (representedTupleSolution (A := A) g H)

/-- Conjugation by genuine group elements preserves the representation
equations and acts on their solution space. -/
instance representedSurfaceMulAction (g : ℕ) (H : Subgroup Aˣ) :
    MulAction H (RepresentedSurface g H) where
  smul a u := ⟨conjugateTuple (a,u.val), by
    change Weil.handleWord ((MulAut.conj a).toMonoidHom ∘ u.val) (List.finRange g) = 1
    rw [← Weil.map_handleWord]
    have h : Weil.handleWord u.val (List.finRange g) = 1 := u.property
    rw [h,map_one]⟩
  one_smul u := by
    apply Subtype.ext
    funext j
    change MulAut.conj (1 : H) (u.val j) = u.val j
    simp
  mul_smul a b u := by
    apply Subtype.ext
    funext j
    change MulAut.conj (a*b) (u.val j) = MulAut.conj a (MulAut.conj b (u.val j))
    simp only [MulAut.conj_apply]
    group

omit [FiniteDimensional ℝ A] in
/-- Simultaneous conjugation is continuous in the inherited topology. -/
instance representedSurfaceContinuousSMul (g : ℕ) (H : Subgroup Aˣ) :
    ContinuousSMul H (RepresentedSurface g H) where
  continuous_smul := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    change Continuous fun p : H × RepresentedSurface g H => p.1 * p.2.val j * p.1⁻¹
    have first : Continuous (Prod.fst : H × RepresentedSurface g H → H) := continuous_fst
    have tuple : Continuous (fun p : H × RepresentedSurface g H => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (first.mul ((continuous_apply j).comp tuple)).mul first.inv

/-- The point of the generator-tuple space given by a surface representation. -/
def representedSurfacePoint (ρ : Weil.SurfaceGroup g →* H) : RepresentedSurface g H :=
  ⟨fun j => ρ (PresentedGroup.of j),Weil.representation_relation ρ⟩

omit [FiniteDimensional ℝ A] in
/-- The log coordinates of a differentiable family of represented
generators have the right-trivialized derivative of that family. -/
theorem representedSurface_logPath
    (chart : MatrixGroupExponentialChart H L)
    (family : ℝ → Weil.SurfaceGroup g →* H) (v : Fin g × Bool → L)
    (derivative : ∀ j, HasRightDerivative (fun t => (family t (PresentedGroup.of j)).val) (v j).val) :
    let path := fun t => logarithmicGeneratorTuple chart (family 0) (representedSurfacePoint (family t)).val
    path 0 = 0 ∧ HasDerivAt path v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), surfaceSolution (family 0) (path t) := by
  let u := fun t j => family t (PresentedGroup.of j)
  let norm := fun t j => (↑((u t j * (u 0 j)⁻¹).val) : A)
  have normAt (j : Fin g × Bool) : norm 0 j = 1 := by
    simp [norm]
  have normD (j : Fin g × Bool) : HasDerivAt (fun t => norm t j) (v j).val 0 := by
    have d := (derivative j : HasDerivAt (fun t => ((u t j).val : A))
      ((v j).val * ((u 0 j).val : A)) 0).mul_const (↑(u 0 j).val⁻¹ : A)
    have cancel : ((v j).val * ((u 0 j).val : A)) * (↑(u 0 j).val⁻¹ : A) = (v j).val := by
      rw [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    change HasDerivAt (fun t => norm t j)
      (((v j).val * ((u 0 j).val : A)) * (↑(u 0 j).val⁻¹ : A)) 0 at d
    rwa [cancel] at d
  change (fun j => chart.coordinate (norm 0 j)) = 0 ∧
    HasDerivAt (fun t j => chart.coordinate (norm t j)) v 0 ∧ _
  refine ⟨funext fun j => (congrArg chart.coordinate (normAt j)).trans chart.atOne,?_,?_⟩
  · apply hasDerivAt_pi.2
    intro j
    have dc := (chart.smooth.differentiableAt (by simp)).hasFDerivAt
    simpa only [chart.tangent (v j)] using! dc.comp_hasDerivAt_of_eq 0 (normD j) (normAt j).symm
  · have normNear (j : Fin g × Bool) :
        Tendsto (fun t => norm t j) (𝓝 0) (𝓝 1) := normAt j ▸ (normD j).continuousAt
    have decoded : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
        exponentialUnit (chart.coordinate (norm t j)).val = (u t j * (u 0 j)⁻¹).val := by
      apply Filter.eventually_all.2
      intro j
      filter_upwards [(normNear j).eventually chart.rightInverse] with t ht
      apply Units.ext
      exact ht (u t j * (u 0 j)⁻¹) rfl
    filter_upwards [decoded] with t ht
    have eq : exponentialGenerators L (fun j => (u 0 j).val) (fun j => chart.coordinate (norm t j)) =
        fun j => (u t j).val := by
      funext j
      change exponentialUnit (chart.coordinate (norm t j)).val * (u 0 j).val = _
      rw [ht j,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]
    change Weil.handleWord
      (exponentialGenerators L (fun j => (u 0 j).val) (fun j => chart.coordinate (norm t j)))
      (List.finRange g) = 1
    rw [eq]
    exact Weil.representation_relation (H.subtype.comp (family t))

set_option maxHeartbeats 800000 in
/-- The orbit chart identifies the exponential section of the
surface relation with its actual orbit class. -/
theorem representedSurface_orbitChart_of_product_with_section
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv ρ).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0
      (((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp S.subtypeL))
    (transporters : HitchinSlice.OrbitTransportersNearIdentity (G := H) (representedSurfacePoint ρ)) :
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    ∃ U : Set S, ∃ V : Set Q,
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ HitchinSlice.orbitMk (representedSurfacePoint ρ) ∈ V ∧
      ∃ solved : ∀ s ∈ U, representedTupleSolution g H
        (fun j => representedExponential expMem (P.sectionMap s j) * ρ (PresentedGroup.of j)),
      ∃ e : U ≃ₜ V,
        (∀ s : U, (e s : Q) = HitchinSlice.orbitMk
          (⟨fun j => representedExponential expMem (P.sectionMap s j) * ρ (PresentedGroup.of j),
            solved s s.property⟩ : RepresentedSurface g H)) ∧
        ∀ᶠ z : RepresentedSurface g H in 𝓝 (representedSurfacePoint ρ),
          ∃ hz : HitchinSlice.orbitMk z ∈ V,
            (e.symm ⟨HitchinSlice.orbitMk z,hz⟩ : S) =
              (P.coordinates (logarithmicGeneratorTuple chart ρ z.val)).2 := by
  obtain ⟨G,hG,hSection⟩ :=
    representedTuples_solutionProductGerm_of_product_with_section chart ρ inv expMem P
  obtain ⟨groupChart,hOne,atOne,_,backward⟩ := chart.exists_groupPartialHomeomorph expMem
  have identity (z : Fin g × Bool → H) :
      conjugateTuple (representedExponential expMem (0 : L),z) = z := by
    have e0 : representedExponential expMem (0 : L) = 1 := by
      apply Subtype.ext
      exact exponentialUnit_zero
    rw [e0]
    funext j
    change MulAut.conj (1 : H) (z j) = z j
    simp
  have agrees (a : L) (_ : a ∈ groupChart.target) (z : RepresentedSurface g H) :
      ((groupChart.symm a • z : RepresentedSurface g H) : Fin g × Bool → H) =
        conjugateTuple (representedExponential expMem a,z.val) := by
    rw [congrFun backward a]
    rfl
  obtain ⟨U,V,hU,h0,hV,hx,hSolved,e,hOrbit,labels⟩ :=
    G.exists_regular_orbit_chart_of_transporters (Weil.representation_relation ρ)
      groupChart hOne atOne identity agrees transporters
  have hSolved' (s : S) (hs : s ∈ U) : representedTupleSolution g H
      (fun j => representedExponential expMem (P.sectionMap s j) * ρ (PresentedGroup.of j)) := by
    simpa only [hSection] using hSolved s hs
  refine ⟨U,V,hU,h0,hV,hx,hSolved',e,?_,?_⟩
  · intro s
    rw [hOrbit]
    apply congrArg (HitchinSlice.orbitMk (G := H))
    exact Subtype.ext (congrFun hSection s)
  · simpa only [hG,Function.comp_apply] using! labels

set_option maxHeartbeats 800000 in
/-- The slice labels in the orbit chart agree with those of the
smooth local product of the surface relation. -/
theorem representedSurface_orbitChart_of_product
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv ρ).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0
      (((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp S.subtypeL))
    (transporters : HitchinSlice.OrbitTransportersNearIdentity (G := H) (representedSurfacePoint ρ)) :
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    ∃ U : Set S, ∃ V : Set Q,
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ HitchinSlice.orbitMk (representedSurfacePoint ρ) ∈ V ∧
      ∃ e : U ≃ₜ V,
        ∀ᶠ z : RepresentedSurface g H in 𝓝 (representedSurfacePoint ρ),
          ∃ hz : HitchinSlice.orbitMk z ∈ V,
            (e.symm ⟨HitchinSlice.orbitMk z,hz⟩ : S) =
              (P.coordinates (logarithmicGeneratorTuple chart ρ z.val)).2 := by
  obtain ⟨U,V,hU,h0,hV,hx,_,e,_,labels⟩ :=
    representedSurface_orbitChart_of_product_with_section chart ρ inv expMem P transporters
  exact ⟨U,V,hU,h0,hV,hx,e,labels⟩

/-- On the proper free locus, the actual orbit space of represented
surface tuples inherits the chart from the constructed slice. -/
theorem representedSurface_exists_orbitChart
    [ProperSMul H (RepresentedSurface g H)]
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn H L inv a x) (matrixAdjointOn H L inv a y) =
      pairing x y)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0)
    (freeAt : ∀ a : H, (∀ j, Commute a (ρ (PresentedGroup.of j))) → a = 1) :
    let K := (surfaceRelationCLM H L inv ρ).ker
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    ∃ S : Submodule ℝ K, ∃ U : Set S, ∃ V : Set Q,
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧
        HitchinSlice.orbitMk (representedSurfacePoint ρ) ∈ V ∧ Nonempty (U ≃ₜ V) := by
  obtain ⟨S,⟨P⟩⟩ := surfaceRepresentation_solutionProduct chart ρ inv expMem pairing preserves centralizer
  have hfree (a : H) (h : a • representedSurfacePoint ρ = representedSurfacePoint ρ) : a = 1 := by
    apply freeAt a
    intro j
    have eq := congrArg (fun z : RepresentedSurface g H => z.val j) h
    change a * ρ (PresentedGroup.of j) * a⁻¹ = ρ (PresentedGroup.of j) at eq
    have eq' := congrArg (fun x : H => x*a) eq
    change (a * ρ (PresentedGroup.of j) * a⁻¹) * a = ρ (PresentedGroup.of j) * a at eq'
    change a * ρ (PresentedGroup.of j) = ρ (PresentedGroup.of j) * a
    rwa [inv_mul_cancel_right] at eq'
  obtain ⟨U,V,hU,h0,hV,hx,e,_⟩ := representedSurface_orbitChart_of_product chart ρ inv expMem P
    (HitchinSlice.TransportersNearIdentity.nearby_orbits (fun _ =>
      HitchinSlice.exists_transporter_neighborhood (representedSurfacePoint ρ) hfree))
  exact ⟨S,U,V,hU,h0,hV,hx,⟨e⟩⟩

set_option maxHeartbeats 800000 in
/-- In the actual orbit chart, a differentiable family has zero
first variation precisely when its generator derivative is tangent
to simultaneous conjugation. -/
theorem representedSurface_orbitChart_stationary_iff
    (chart : MatrixGroupExponentialChart H L)
    (family : ℝ → Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv (family 0)).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart (family 0)) (surfaceSolution (family 0)) 0
      (((surfaceRelationCLM H L inv (family 0)).ker).subtypeL.comp S.subtypeL))
    (transporters : HitchinSlice.OrbitTransportersNearIdentity (G := H) (representedSurfacePoint (family 0)))
    (v : Fin g × Bool → L)
    (derivative : ∀ j, HasRightDerivative (fun t => (family t (PresentedGroup.of j)).val) (v j).val) :
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    let orbit := fun t => HitchinSlice.orbitMk (G := H) (representedSurfacePoint (family t))
    ∃ U : Set S, ∃ V : Set Q, IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ orbit 0 ∈ V ∧
      ∃ e : U ≃ₜ V, ∃ label : ℝ → S,
        (∀ᶠ t in 𝓝 (0 : ℝ), ∃ ht : orbit t ∈ V, (e.symm ⟨orbit t,ht⟩ : S) = label t) ∧
        (HasDerivAt label 0 0 ↔ ∃ z : L, ∀ j, (v j).val =
          z.val - matrixAdjoint (family 0 (PresentedGroup.of j)).val z.val) := by
  obtain ⟨U,V,hU,h0,hV,hx,e,hLabel⟩ :=
    representedSurface_orbitChart_of_product chart (family 0) inv expMem P transporters
  let path := fun t => logarithmicGeneratorTuple chart (family 0) (representedSurfacePoint (family t)).val
  obtain ⟨p0,dp,solved⟩ := representedSurface_logPath chart family v derivative
  have near : Tendsto (fun t => representedSurfacePoint (family t))
      (𝓝 (0 : ℝ)) (𝓝 (representedSurfacePoint (family 0))) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j => ?_)
    change Tendsto (fun t => family t (PresentedGroup.of j)) (𝓝 0) (𝓝 (family 0 (PresentedGroup.of j)))
    refine tendsto_subtype_rng.2 ?_
    change ContinuousAt (fun t => (family t (PresentedGroup.of j)).val) 0
    exact Units.isOpenEmbedding_val.isEmbedding.isInducing.continuousAt_iff.mpr
      (derivative j).continuousAt
  refine ⟨U,V,hU,h0,hV,hx,e,fun t => (P.coordinates (path t)).2,near.eventually hLabel,?_⟩
  rw [surfaceSolution_stationary_slice_iff chart (family 0) inv P p0 dp solved]
  refine exists_congr fun z => ⟨?_,?_⟩
  · intro hz j
    rw [hz]
    simp only [surfaceOrbitCLM_apply,Submodule.coe_sub,matrixAdjointOn_val]
  · intro hz
    funext j
    apply Subtype.ext
    rw [surfaceOrbitCLM_apply,Submodule.coe_sub,matrixAdjointOn_val]
    exact hz j

end NonlinearHodge.PaperGeometry.RelativeHolonomy