import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinRepresentationLevel
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStationaryGaugeSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local exponential coordinates for represented stabilizers -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A W : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ A] in
/-- A regular level containing the kernel of its own differential
agrees locally with that kernel, at the common origin. -/
private theorem eventually_mem_ker_of_level {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (f : A → T) (D : A →L[ℝ] T) (d : HasStrictFDerivAt f D 0)
    (onto : D.range = ⊤) (onKer : ∀ x : D.ker, f x.val = 0) :
    ∀ᶠ x : A in 𝓝 0, f x = 0 → x ∈ D.ker := by
  obtain ⟨right,hr⟩ := D.exists_rightInverse_of_surjective onto
  have split := D.closedComplemented_ker_of_rightInverse right
    (fun y => DFunLike.congr_fun hr y)
  let p := Classical.choose split
  let e := d.implicitToOpenPartialHomeomorphOfComplemented f D onto split
  have origin : (0 : A) ∈ e.source := d.mem_implicitToOpenPartialHomeomorphOfComplemented_source onto split
  have near₁ : ∀ᶠ x : A in 𝓝 0, x ∈ e.source := e.open_source.mem_nhds origin
  have near₂ : ∀ᶠ x : A in 𝓝 0, (p x : A) ∈ e.source := by
    have atOrigin : ((D.ker).subtypeL.comp p) 0 ∈ e.source := by simpa using origin
    exact ((D.ker).subtypeL.comp p).continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds atOrigin)
  filter_upwards [near₁,near₂] with x hx hpx zero
  have e₁ : e x = (0,p x) := by
    rw [d.implicitToOpenPartialHomeomorphOfComplemented_apply onto split, zero, sub_zero]
  have e₂ : e (p x : A) = (0,p x) := by
    simpa only [zero_add,add_zero,onKer] using
      d.implicitToOpenPartialHomeomorphOfComplemented_apply_ker onto split (p x)
  have eq := e.injOn hx hpx (e₁.trans e₂.symm)
  exact eq.symm ▸ (p x).property

namespace SmoothUnitRepresentation

variable (R : SmoothUnitRepresentation A W) (w : W)

/-- Near zero, exponentiation lands in the represented stabilizer
exactly on the infinitesimal stabilizer. -/
theorem eventually_exponentialUnit_mem_iff
    (smooth : ContDiffAt ℝ ∞ R.action 1) :
    ∀ᶠ x : A in 𝓝 0, exponentialUnit x ∈ R.stabilizer w ↔ x ∈ R.stabilizerLie w := by
  let eval := ContinuousLinearMap.apply ℝ W w
  let tangent := eval.comp R.infinitesimal
  let image := tangent.range
  obtain ⟨P,hP⟩ := image.subtype.exists_leftInverse_of_injective image.ker_subtype
  let projection : W →L[ℝ] image := P.toContinuousLinearMap
  let D := projection.comp tangent
  have restrict (x : A) : D x = ⟨tangent x,⟨x,rfl⟩⟩ := by
    let y : image := ⟨tangent x,⟨x,rfl⟩⟩
    exact DFunLike.congr_fun hP y
  have ker : D.ker = R.stabilizerLie w := by
    ext x
    change D x = 0 ↔ tangent x = 0
    rw [restrict]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have onto : D.range = ⊤ := LinearMap.range_eq_top.mpr fun y => by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,(restrict x).trans (Subtype.ext hx)⟩
  let orbit (x : A) := R.action (NormedSpace.exp x) w - w
  let f := projection ∘ orbit
  have smoothExp : ContDiffAt ℝ ∞ (NormedSpace.exp) (0 : A) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) 0).contDiffAt
  have smoothAction : ContDiffAt ℝ ∞ R.action (NormedSpace.exp (0 : A)) := by
    simpa only [NormedSpace.exp_zero] using smooth
  have smoothF : ContDiffAt ℝ ∞ f 0 :=
    projection.contDiff.contDiffAt.comp _ ((eval.contDiff.contDiffAt.comp _
      (smoothAction.comp _ smoothExp)).sub contDiffAt_const)
  have dAction : HasFDerivAt R.action R.infinitesimal (NormedSpace.exp (0 : A)) := by
    rw [NormedSpace.exp_zero]
    exact (R.differentiable 1).hasFDerivAt
  have dF : HasFDerivAt f D 0 := by
    have d := projection.hasFDerivAt.comp (0 : A) ((eval.hasFDerivAt.comp (0 : A)
      (dAction.comp (0 : A) (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)))).sub_const w)
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using! d
  have hZ (x : A) (hx : exponentialUnit x ∈ R.stabilizer w) : f x = 0 := by
    change R.action (exponentialUnit x : A) w = w at hx
    rw [exponentialUnit_val] at hx
    change projection (R.action (NormedSpace.exp x) w - w) = 0
    rw [hx,sub_self,map_zero]
  have onKer (x : D.ker) : f x.val = 0 :=
    hZ _ (R.exponentialUnit_mem w ⟨x.val,ker ▸ x.property⟩)
  have near := eventually_mem_ker_of_level f D
    (smoothF.hasStrictFDerivAt dF (by simp)) onto onKer
  filter_upwards [near] with x hx
  exact ⟨fun h => ker ▸ hx (hZ x h), fun h => R.exponentialUnit_mem w ⟨x,h⟩⟩

end SmoothUnitRepresentation

/-- A local group chart in which the inverse is the matrix exponential.
The right inverse is tested on group elements in an ambient neighborhood. -/
structure MatrixGroupExponentialChart (H : Subgroup Aˣ) (L : Submodule ℝ A)
    extends MatrixGroupIdentityChart H L where
  leftInverse : ∀ᶠ v : L in 𝓝 0, coordinate (NormedSpace.exp v.val) = v
  rightInverse : ∀ᶠ x : A in 𝓝 1, ∀ g : H, (g.val : A) = x →
    NormedSpace.exp (coordinate x).val = x

/-- Local inverse germs that are continuous on neighborhoods give a
partial homeomorphism with the specified forward and inverse maps. -/
private theorem exists_partialHomeomorph_of_localInverses {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (g : Y → X)
    (x : X) (y : Y) (base : f x = y)
    (fcont : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (gcont : Continuous g)
    (left : ∀ᶠ z in 𝓝 x, g (f z) = z) (right : ∀ᶠ w in 𝓝 y, f (g w) = w) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (e : X → Y) = f ∧ (e.symm : Y → X) = g := by
  obtain ⟨U,hU,openU,xU⟩ := eventually_nhds_iff.1 (fcont.and left)
  obtain ⟨V,hV,openV,yV⟩ := eventually_nhds_iff.1 right
  have hf : ContinuousOn f U := fun z hz => (hU z hz).1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' V
      target := V ∩ g ⁻¹' U
      map_source' := fun z hz => by
        refine ⟨hz.2,?_⟩
        change g (f z) ∈ U
        rw [(hU z hz.1).2]
        exact hz.1
      map_target' := fun w hw => by
        refine ⟨hw.2,?_⟩
        change f (g w) ∈ V
        rw [hV w hw.1]
        exact hw.1
      left_inv' := fun z hz => (hU z hz.1).2
      right_inv' := fun w hw => hV w hw.1
      open_source := hf.isOpen_inter_preimage openU openV
      open_target := openV.inter (openU.preimage gcont)
      continuousOn_toFun := hf.mono inter_subset_left
      continuousOn_invFun := gcont.continuousOn }
  refine ⟨e,⟨xU,?_⟩,rfl,rfl⟩
  change f x ∈ V
  rwa [base]

/-- The exponential as a map into a chosen represented matrix group. -/
def representedExponential {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H) (v : L) : H :=
  ⟨exponentialUnit v.val, expMem v⟩

omit [FiniteDimensional ℝ A] in
theorem representedExponential_continuous {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H) :
    Continuous (representedExponential expMem) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have h : Continuous (fun v : L => exponentialUnit v.val) := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def,exponentialUnit_val] using
      NormedSpace.exp_continuous.comp (continuous_subtype_val : Continuous (Subtype.val : L → A))
  exact h.subtype_mk _

omit [FiniteDimensional ℝ A] in
/-- The constructed group logarithm and exponential are an actual
partial homeomorphism for the topology of the represented group. -/
theorem MatrixGroupExponentialChart.exists_groupPartialHomeomorph
    {H : Subgroup Aˣ} {L : Submodule ℝ A} (chart : MatrixGroupExponentialChart H L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H) :
    ∃ e : OpenPartialHomeomorph H L, 1 ∈ e.source ∧ e 1 = 0 ∧
      (e : H → L) = (fun h => chart.coordinate (h.val : A)) ∧
      (e.symm : L → H) = representedExponential expMem := by
  let val : H → A := fun h => h.val
  let f : H → L := chart.coordinate ∘ val
  let e := representedExponential expMem
  have continuousVal : Continuous val := Units.continuous_val.comp continuous_subtype_val
  have nearVal : Tendsto val (𝓝 (1 : H)) (𝓝 1) := continuousVal.continuousAt
  have nearF : ∀ᶠ h : H in 𝓝 1, ContinuousAt f h := by
    obtain ⟨U,hU,smooth⟩ := chart.smooth.contDiffOn (m := 0) (by simp) (by simp)
    obtain ⟨V,hVU,openV,oneV⟩ := mem_nhds_iff.1 hU
    have hc := smooth.continuousOn.mono hVU
    filter_upwards [nearVal.eventually (openV.mem_nhds oneV)] with h hh
    exact ((hc (val h) hh).continuousAt (openV.mem_nhds hh)).comp continuousVal.continuousAt
  have left : ∀ᶠ h : H in 𝓝 1, e (f h) = h := by
    filter_upwards [nearVal.eventually chart.rightInverse] with h hh
    apply Subtype.ext
    apply Units.ext
    change (exponentialUnit (f h).val : A) = _
    rw [exponentialUnit_val]
    exact hh h rfl
  have right : ∀ᶠ v : L in 𝓝 0, f (e v) = v := by
    filter_upwards [chart.leftInverse] with v hv
    change chart.coordinate (exponentialUnit v.val : A) = v
    rwa [exponentialUnit_val]
  obtain ⟨P,hP,forward,backward⟩ := exists_partialHomeomorph_of_localInverses f e 1 0
    chart.atOne nearF (representedExponential_continuous expMem) left right
  refine ⟨P,hP,?_ ,forward,backward⟩
  exact (congrFun forward 1).trans chart.atOne

/-- A finite centralizer of the generator values has no nonzero
infinitesimal centralizer in a Lie algebra exponentiating into the group. -/
theorem infinitesimalCentralizer_eq_zero_of_finite
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {G : Subgroup Bˣ} {L : Submodule ℝ B} (ρ : Weil.SurfaceGroup g →* G)
    (inv : ∀ a : G, ∀ v : L, matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ G)
    (finite : {a : G | ∀ j, Commute a (ρ (PresentedGroup.of j))}.Finite)
    (q : L) (fixed : ∀ j, matrixAdjointOn G L inv (ρ (PresentedGroup.of j)) q = q) :
    q = 0 := by
  let matrix (a : G) : B := a.val
  let u : Fin g × Bool → B := fun j => matrix (ρ (PresentedGroup.of j))
  have finiteMatrix : {a ∈ range matrix | ∀ j, Commute a (u j)}.Finite :=
    (finite.image matrix).subset (by
      rintro _ ⟨⟨a,rfl⟩,commutes⟩
      refine ⟨a,fun j => ?_,rfl⟩
      apply Subtype.ext
      apply Units.ext
      exact (commutes j).eq)
  have commute (j : Fin g × Bool) : Commute q.val (u j) := by
    let a := (ρ (PresentedGroup.of j)).val
    have eq : matrixAdjoint a q.val = q.val := congrArg Subtype.val (fixed j)
    have eq' := congrArg (fun x : B => x * (a : B)) eq
    change ((a : B) * q.val * (↑a⁻¹ : B)) * (a : B) = q.val * (a : B) at eq'
    rw [mul_assoc ((a : B) * q.val), ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at eq'
    exact eq'.symm
  apply Subtype.ext
  apply eq_zero_of_finite_matrix_centralizer u (range matrix) finiteMatrix commute
  exact Eventually.of_forall fun t =>
    ⟨⟨exponentialUnit (t • q).val, expMem (t • q)⟩, exponentialUnit_val _⟩

namespace SmoothUnitRepresentation

variable (R : SmoothUnitRepresentation A W) (w : W)

/-- Construct the identity chart of the stabilizer using the ambient
inverse of the exponential and a linear projection onto the Lie algebra. -/
def stabilizerExponentialChart (smooth : ContDiffAt ℝ ∞ R.action 1) :
    MatrixGroupExponentialChart (R.stabilizer w) (R.stabilizerLie w) := by
  let L := R.stabilizerLie w
  have existsP := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let p : A →L[ℝ] L := existsP.choose.toContinuousLinearMap
  have proj (v : L) : p v.val = v := DFunLike.congr_fun existsP.choose_spec v
  let E := ContinuousLinearEquiv.refl ℝ A
  have smoothExp : ContDiffAt ℝ ∞ (NormedSpace.exp) (0 : A) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) 0).contDiffAt
  have derivative : HasFDerivAt (NormedSpace.exp) (E : A →L[ℝ] A) 0 :=
    hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  have strict := smoothExp.hasStrictFDerivAt derivative (by simp)
  let log := smoothExp.localInverse derivative (by simp)
  have logOne : log (1 : A) = 0 := by
    have h := smoothExp.localInverse_apply_image derivative (by simp)
    rwa [NormedSpace.exp_zero] at h
  have logSmooth : ContDiffAt ℝ ∞ log (1 : A) := by
    have h := smoothExp.to_localInverse derivative (by simp)
    rwa [NormedSpace.exp_zero] at h
  have dLog : HasFDerivAt log (ContinuousLinearMap.id ℝ A) (1 : A) := by
    have d := strict.to_localInverse.hasFDerivAt
    change HasFDerivAt log (ContinuousLinearMap.id ℝ A) (NormedSpace.exp (0 : A)) at d
    rwa [NormedSpace.exp_zero] at d
  have expLog : ∀ᶠ x : A in 𝓝 1, NormedSpace.exp (log x) = x := by
    have h := strict.eventually_right_inverse
    change ∀ᶠ x in 𝓝 (NormedSpace.exp (0 : A)), NormedSpace.exp (log x) = x at h
    rwa [NormedSpace.exp_zero] at h
  have logExp : ∀ᶠ x : A in 𝓝 0, log (NormedSpace.exp x) = x :=
    strict.eventually_left_inverse
  have logTendsto : Tendsto log (𝓝 1) (𝓝 0) :=
    logOne ▸ logSmooth.continuousAt
  have nearLie : ∀ᶠ x : A in 𝓝 1, ∀ g : R.stabilizer w, (g.val : A) = x → log x ∈ L := by
    filter_upwards [expLog, logTendsto.eventually (R.eventually_exponentialUnit_mem_iff w smooth)]
      with x hx hm g hg
    have eq : exponentialUnit (log x) = g.val :=
      Units.ext ((exponentialUnit_val (log x)).trans (hx.trans hg.symm))
    exact hm.mp (eq.symm ▸ g.property)
  have right : ∀ᶠ x : A in 𝓝 1, ∀ g : R.stabilizer w, (g.val : A) = x →
      NormedSpace.exp (p (log x)).val = x := by
    filter_upwards [expLog, nearLie] with x hx hm g hg
    have eq : (p (log x)).val = log x := congrArg Subtype.val (proj ⟨log x,hm g hg⟩)
    rw [eq,hx]
  refine { coordinate := p ∘ log
           smooth := p.contDiff.contDiffAt.comp _ logSmooth
           atOne := by simp [Function.comp_apply,logOne]
           tangent := ?_
           detectsIdentity := ?_
           leftInverse := ?_
           rightInverse := right }
  · intro v
    rw [(p.hasFDerivAt.comp _ dLog).fderiv, ContinuousLinearMap.comp_id]
    exact proj v
  · filter_upwards [right] with x hx g hg
    refine ⟨?_,?_⟩
    · intro h
      have eq := hx g hg
      rwa [show p (log x) = 0 from h,Submodule.coe_zero,NormedSpace.exp_zero,eq_comm] at eq
    · intro h
      simp [Function.comp_apply,h,logOne]
  · filter_upwards [(L.subtypeL.continuous.tendsto (0 : L)).eventually logExp] with x hx
    change p (log (NormedSpace.exp x.val)) = x
    rw [show log (NormedSpace.exp x.val) = x.val from hx]
    exact proj x

/-- The relation chart for a surface representation in a smooth
stabilizer, with the unit-group chart produced internally. -/
theorem stabilizerSurfaceRepresentation_levelChart
    (smooth : ContDiffAt ℝ ∞ R.action 1) {g : ℕ} (ρ : Weil.SurfaceGroup g →* R.stabilizer w)
    (pairing : R.stabilizerLie w ≃ₗ[ℝ] Module.Dual ℝ (R.stabilizerLie w))
    (preserves : ∀ a x y,
      pairing (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) a x)
        (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) a y) = pairing x y)
    (centralizer : ∀ q : R.stabilizerLie w, (∀ j,
      matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w)
        (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    let L := R.stabilizerLie w
    let D := surfaceRelationCLM (R.stabilizer w) L (R.matrixAdjoint_mem w) ρ
    ∃ e : OpenPartialHomeomorph (Fin g × Bool → L) (L × D.ker),
      0 ∈ e.source ∧ e 0 = (0,0) ∧
      ∀ᶠ v : (Fin g × Bool → L) in 𝓝 0, (e v).1 = 0 ↔
        Weil.handleWord (exponentialGenerators L (fun j => (ρ (PresentedGroup.of j)).val) v)
          (List.finRange g) = 1 :=
  surfaceRepresentation_levelChart (R.stabilizerExponentialChart w smooth).toMatrixGroupIdentityChart
    (R.matrixAdjoint_mem w) ρ (R.exponentialUnit_mem w) pairing preserves centralizer

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ W] in
/-- A finite centralizer in the actual represented group has zero
infinitesimal centralizer on its represented Lie algebra. -/
theorem infinitesimalCentralizer_eq_zero_of_finite
    {g : ℕ} (ρ : Weil.SurfaceGroup g →* R.stabilizer w)
    (finite : {a : R.stabilizer w | ∀ j, Commute a (ρ (PresentedGroup.of j))}.Finite)
    (q : R.stabilizerLie w)
    (fixed : ∀ j, matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w)
      (ρ (PresentedGroup.of j)) q = q) : q = 0 :=
  RelativeHolonomy.infinitesimalCentralizer_eq_zero_of_finite ρ (R.matrixAdjoint_mem w)
    (R.exponentialUnit_mem w) finite q fixed

/-- Exponential generator coordinates around a surface representation,
viewed as elements of the stabilizer itself. -/
def stabilizerPerturbedGenerators {g : ℕ}
    (ρ : Weil.SurfaceGroup g →* R.stabilizer w) (v : Fin g × Bool → R.stabilizerLie w) :
    Fin g × Bool → R.stabilizer w :=
  fun j => ⟨exponentialGenerators (R.stabilizerLie w) (fun j => (ρ (PresentedGroup.of j)).val) v j,
    (R.stabilizer w).mul_mem (R.exponentialUnit_mem w (v j)) (ρ (PresentedGroup.of j)).property⟩

/-- A surface representation with finite centralizer has a local
relation chart in the stabilizer's constructed exponential coordinates.
Points of the level set are exactly the tuples of an actual representation. -/
theorem stabilizerSurfaceRepresentation_levelChart_of_finite_centralizer
    (smooth : ContDiffAt ℝ ∞ R.action 1) {g : ℕ} (ρ : Weil.SurfaceGroup g →* R.stabilizer w)
    (pairing : R.stabilizerLie w ≃ₗ[ℝ] Module.Dual ℝ (R.stabilizerLie w))
    (preserves : ∀ a x y,
      pairing (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) a x)
        (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) a y) = pairing x y)
    (finite : {a : R.stabilizer w | ∀ j, Commute a (ρ (PresentedGroup.of j))}.Finite) :
    let L := R.stabilizerLie w
    let D := surfaceRelationCLM (R.stabilizer w) L (R.matrixAdjoint_mem w) ρ
    ∃ e : OpenPartialHomeomorph (Fin g × Bool → L) (L × D.ker),
      0 ∈ e.source ∧ e 0 = (0,0) ∧
      ∀ᶠ v : (Fin g × Bool → L) in 𝓝 0, (e v).1 = 0 ↔
        ∃! σ : Weil.SurfaceGroup g →* R.stabilizer w,
          ∀ j, σ (PresentedGroup.of j) = R.stabilizerPerturbedGenerators w ρ v j := by
  obtain ⟨e,he,center,level⟩ := R.stabilizerSurfaceRepresentation_levelChart w smooth ρ
    pairing preserves (R.infinitesimalCentralizer_eq_zero_of_finite w ρ finite)
  refine ⟨e,he,center,?_⟩
  filter_upwards [level] with v hv
  rw [← Weil.handleWord_eq_one_iff_existsUnique_representation]
  have eq : (Weil.handleWord (R.stabilizerPerturbedGenerators w ρ v) (List.finRange g)).val =
      Weil.handleWord (exponentialGenerators (R.stabilizerLie w)
        (fun j => (ρ (PresentedGroup.of j)).val) v) (List.finRange g) :=
    Weil.map_handleWord (R.stabilizer w).subtype _ _
  exact hv.trans ⟨fun rel => Subtype.ext (eq.trans rel),fun rel => eq.symm.trans (congrArg Subtype.val rel)⟩

omit [FiniteDimensional ℝ W] in
/-- With finite centralizer, the conjugation directions of a
stabilizer-valued surface representation have a complementary tangent
space inside the kernel of the surface relation. -/
theorem stabilizerSurfaceRepresentation_orbitSplitting_of_finite_centralizer
    {g : ℕ} (ρ : Weil.SurfaceGroup g →* R.stabilizer w)
    (finite : {a : R.stabilizer w | ∀ j, Commute a (ρ (PresentedGroup.of j))}.Finite) :
    let L := R.stabilizerLie w
    let K := (surfaceRelationCLM (R.stabilizer w) L (R.matrixAdjoint_mem w) ρ).ker
    ∃ S : Submodule ℝ K, ∃ e : (L × S) ≃L[ℝ] K,
      ∀ z : L, ∀ s : S,
        e (z,s) = surfaceOrbitCLM (R.stabilizer w) L (R.matrixAdjoint_mem w) ρ z + s.val :=
  surfaceOrbitCLM_exists_splitting (R.matrixAdjoint_mem w) ρ
    (R.infinitesimalCentralizer_eq_zero_of_finite w ρ finite)

end SmoothUnitRepresentation

end NonlinearHodge.PaperGeometry.RelativeHolonomy