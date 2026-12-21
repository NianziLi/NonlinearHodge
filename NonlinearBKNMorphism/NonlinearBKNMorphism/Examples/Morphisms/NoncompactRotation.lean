import NonlinearBKNMorphism.Examples.Morphisms.NoncompactComoment

/-!
# Example 6.13 — rotations as a fiberwise comoment domain

On each punctured fiber we take the real line of rotation fields. We
recover the speed of any admissible family using a local section through
a point of the fiber. Thus the full fiberwise laws apply to every smooth
family taking values in this line, including families given without a
choice of smooth speed.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Translation VectorField Coupling.Global Coupling.Global.FiberComoment
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

local notation "R" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => 𝓘(ℝ, ℂ)
local notation "L" => 𝓘(ℝ, ℝ)
local notation "X" => Source q h₀ h₁
local notation "π₀" => projection q h₀ h₁

/-- Infinitesimal rotation, regarded as a field on one entire fiber. -/
def rotationOnFiber (s : Torus) : ℝ →ₗ[ℝ] ({x : X // π₀ x = s} → ℂ × ℂ) where
  toFun t x := rotationField q h₀ h₁ t x.val
  map_add' t u := funext fun x => (rotation_linear q h₀ h₁ x.val).map_add t u
  map_smul' t u := funext fun x => (rotation_linear q h₀ h₁ x.val).map_smul t u

def rotationEquiv (s : Torus) : ℝ ≃ₗ[ℝ] (rotationOnFiber q h₀ h₁ s).range :=
  LinearEquiv.ofInjective _ (by
    obtain ⟨x,hx⟩ := projection_surjective q h₀ h₁ s
    intro t u h
    exact rotation_faithful q h₀ h₁ x (congrFun h ⟨x,hx⟩))

/-- The comoment evaluates a rotation field by its unique real speed. -/
def rotationComoment : FiberComoment ℂ ℂ π₀ where
  space s := (rotationOnFiber q h₀ h₁ s).range
  vertical := by
    rintro s _ ⟨t,rfl⟩ x
    exact rotation_vertical q h₀ h₁ t x.val
  μ x := ((globalMu_linear q h₀ h₁ x).mk' _).comp (rotationEquiv q h₀ h₁ (π₀ x)).symm.toLinearMap

local notation "C" => rotationComoment q h₀ h₁

variable (Y : (y : Source q h₀ h₁) → TangentSpace 𝓘(ℝ, ℂ × ℂ) y)

private theorem fiber_value (x : X) (t : ℝ) (h : ∀ y, π₀ y = π₀ x → Y y =
    rotationField q h₀ h₁ t y) :
    FiberComoment.along π₀ Y (π₀ x) ∈ (C).space (π₀ x) ∧ (C).value Y x = Metric.globalMu q h₀ h₁ x t := by
  have he : FiberComoment.along π₀ Y (π₀ x) = rotationOnFiber q h₀ h₁ (π₀ x) t :=
    funext fun y => h y.val y.property
  have hm : FiberComoment.along π₀ Y (π₀ x) ∈ (C).space (π₀ x) := ⟨t,he.symm⟩
  refine ⟨hm,(FiberComoment.value_eq C Y hm).trans ?_⟩
  have hu : (⟨FiberComoment.along π₀ Y (π₀ x),hm⟩ : (rotationOnFiber q h₀ h₁ (π₀ x)).range) =
      rotationEquiv q h₀ h₁ (π₀ x) t := Subtype.ext he
  exact congrArg (Metric.globalMu q h₀ h₁ x)
    ((congrArg (rotationEquiv q h₀ h₁ (π₀ x)).symm hu).trans (LinearEquiv.symm_apply_apply _ _))

theorem rotationComoment_value (a : Torus → ℝ) (x : X) :
    (C).value (rotationSection q h₀ h₁ a) x = comoment q h₀ h₁ a x := by
  refine (fiber_value q h₀ h₁ _ x (a (π₀ x)) ?_).2
  intro y hy
  rw [rotationSection,hy]

theorem rotationSection_admissible (a : Torus → ℝ) (ha : ContMDiff S L ∞ a) (r : Torus) :
    (C).Admissible (rotationSection q h₀ h₁ a) r := by
  intro x _
  refine ⟨rotationSection_smooth q h₀ h₁ a ha x,(fiber_value q h₀ h₁ _ x (a (π₀ x)) ?_).1⟩
  intro y hy
  rw [rotationSection,hy]

/-- Every pair of elements in the rotation line commutes, and its bracket
has comoment given by the descended form evaluated on the two generators. -/
theorem rotationComoment_equivariant (x : X) (t u : ℝ) :
    let Z := mlieBracket R (rotationField q h₀ h₁ t) (rotationField q h₀ h₁ u)
    FiberComoment.along π₀ Z (π₀ x) ∈ (C).space (π₀ x) ∧
      (C).value Z x = omega q h₀ h₁ x ![rotationField q h₀ h₁ t x,rotationField q h₀ h₁ u x] := by
  let Z := mlieBracket R (rotationField q h₀ h₁ t) (rotationField q h₀ h₁ u)
  obtain ⟨hm,he⟩ := fiber_value q h₀ h₁ Z x 0
    (fun y _ => (globalMu_equivariant q h₀ h₁ y t u).1)
  exact ⟨hm,he.trans (globalMu_equivariant q h₀ h₁ x t u).2⟩

/-- Recover the rotation speed on each fiber where the given field belongs
to the rotation line. Only the values on admissible fibers will be used. -/
def fiberSpeed (s : Torus) : ℝ := by
  classical
  exact if h : FiberComoment.along π₀ Y s ∈ (rotationOnFiber q h₀ h₁ s).range then
    (rotationEquiv q h₀ h₁ s).symm ⟨_,h⟩ else 0

private theorem speed_at {r : Torus} (hY : (C).Admissible Y r) (x : X)
    (hx : π₀ x ∈ (chartAt ℂ r).source) :
    Y x = rotationSection q h₀ h₁ (fiberSpeed q h₀ h₁ Y) x := by
  classical
  have hm : FiberComoment.along π₀ Y (π₀ x) ∈ (rotationOnFiber q h₀ h₁ (π₀ x)).range := (hY x hx).2
  let e := rotationEquiv q h₀ h₁ (π₀ x)
  have he : rotationOnFiber q h₀ h₁ (π₀ x) (fiberSpeed q h₀ h₁ Y (π₀ x)) =
      FiberComoment.along π₀ Y (π₀ x) := by
    rw [fiberSpeed,dite_eq_left hm]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_,hm⟩)
  exact (congrFun he ⟨x,rfl⟩).symm

private theorem speed_near {r : Torus} (hY : (C).Admissible Y r) (x : X)
    (hx : π₀ x ∈ (chartAt ℂ r).source) :
    Y =ᶠ[𝓝 x] rotationSection q h₀ h₁ (fiberSpeed q h₀ h₁ Y) ∧
      (C).value Y =ᶠ[𝓝 x] comoment q h₀ h₁ (fiberSpeed q h₀ h₁ Y) := by
  have hn := (projection_continuous q h₀ h₁).continuousAt.eventually
    ((chartAt ℂ r).open_source.eventually_mem hx)
  constructor
  · filter_upwards [hn] with y hy
    exact speed_at q h₀ h₁ Y hY y hy
  · filter_upwards [hn] with y hy
    refine (fiber_value q h₀ h₁ Y y (fiberSpeed q h₀ h₁ Y (π₀ y)) ?_).2
    intro z hz
    rw [speed_at q h₀ h₁ Y hY z (hz.symm ▸ hy),rotationSection,hz]

/-- Reading the velocity on a local section with constant nonzero fiber
coordinate recovers the speed as a smooth base function. -/
theorem fiberSpeed_smoothAt {r : Torus} (hY : (C).Admissible Y r) (x : X)
    (hx : π₀ x ∈ (chartAt ℂ r).source) :
    ContMDiffAt S L ∞ (fiberSpeed q h₀ h₁ Y) (π₀ x) := by
  let s := π₀ x
  let c := chartAt (ℂ × ℂ) x
  let d := chartAt ℂ s
  let z := (c x).2
  let j (t : Torus) := (d t,z)
  let σ := c.symm ∘ j
  have hj : ContMDiffAt S R ∞ j s :=
    ((contMDiffOn_chart (I := S) (x := s) (n := ∞)).contMDiffAt
      (d.open_source.mem_nhds (mem_chart_source _ _))).prodMk_space contMDiffAt_const
  have ht : j s ∈ c.target := c.map_source (mem_chart_source _ x)
  have hs : σ s = x := c.left_inv (mem_chart_source _ x)
  have hσ : ContMDiffAt S R ∞ σ s :=
    ((contMDiffOn_chart_symm (I := R) (x := x) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds ht)).comp s hj
  let e := trivializationAt (ℂ × ℂ) (TangentSpace R) x
  let g (y : X) := (e ⟨y,Y y⟩).2
  have hg : ContMDiffAt R R ∞ g (σ s) := by
    rw [hs]
    exact (Bundle.contMDiffAt_totalSpace_iff.mp (hY x hx).1).2
  let k (v : ℂ × ℂ) := (v.2 / (I * z)).re
  have hk : ContDiff ℝ ∞ k := by
    simp only [k,div_eq_mul_inv]
    exact reCLM.contDiff.comp (contDiff_snd.mul contDiff_const)
  have hw := hk.contMDiff.contMDiffAt.comp s (hg.comp s hσ)
  apply hw.congr_of_eventuallyEq
  filter_upwards [hj.continuousAt.eventually (c.open_target.eventually_mem ht),
    d.open_source.eventually_mem (mem_chart_source _ s),
    (chartAt ℂ r).open_source.eventually_mem hx] with t ht' hd hr
  have hπ : π₀ (σ t) = t := sheet_right (center s) hd
  have hc : σ t ∈ c.source := c.map_target ht'
  have hp : c (σ t) = (d t,z) := c.right_inv ht'
  have he : g (σ t) = mfderiv R R c (σ t) (Y (σ t)) := by
    have h : MDifferentiableAt R R c (σ t) :=
      ((contMDiffOn_chart (I := R) (x := x) (n := ∞)).contMDiffAt
        (c.open_source.mem_nhds hc)).mdifferentiableAt (by simp)
    unfold g e
    rw [TangentBundle.trivializationAt_apply,mfderiv,ite_eq_left h]
    rfl
  have hrot : g (σ t) = (0,Metric.rotation (fiberSpeed q h₀ h₁ Y t) z) := by
    rw [he,speed_at q h₀ h₁ Y hY (σ t) (hπ.symm ▸ hr)]
    unfold rotationSection
    rw [hπ]
    refine (rotation_chart q h₀ h₁ (center s) (σ t) hc _).trans ?_
    have h := congrArg (fun p : ℂ × ℂ => ((0 : ℂ),Metric.rotation (fiberSpeed q h₀ h₁ Y t) p.2)) hp
    exact h
  have hz : z ≠ 0 := ht.2
  change fiberSpeed q h₀ h₁ Y t = k (g (σ t))
  rw [hrot]
  simp only [k,Metric.rotation,mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero I_ne_zero hz),
    ofReal_re]

private theorem comoment_derivative_aux (a : X → ℝ) (x : X) (v : ℂ × ℂ)
    (ha : MDifferentiableAt R L a x) (hv : mfderiv R L a x v = 0) :
    mfderiv R L (fun y => Metric.globalMu q h₀ h₁ y (a y)) x v =
      mfderiv ((R).prod L) L (fun y : X × ℝ => Metric.globalMu q h₀ h₁ y.1 y.2)
        (x,a x) (v,0) := by
  have hi : MDifferentiableAt R R (id : X → X) x := mdifferentiableAt_id
  have hm := (globalMu_smooth q h₀ h₁).mdifferentiable (by simp) (x,a x)
  have hc := mfderiv_comp x hm (hi.prodMk ha)
  rw [mfderiv_prodMk hi ha] at hc
  refine (DFunLike.congr_fun hc v).trans ?_
  exact congrArg (mfderiv ((R).prod L) L (fun y : X × ℝ => Metric.globalMu q h₀ h₁ y.1 y.2)
    (x,a x)) (Prod.ext (DFunLike.congr_fun (mfderiv_id (I := R) (x := x)) v) hv)

theorem comoment_hamiltonian (a : Torus → ℝ) (x : X) (ha : MDifferentiableAt S L a (π₀ x))
    (v : ℂ × ℂ) (hv : mfderiv R S π₀ x v = 0) :
    mfderiv R L (comoment q h₀ h₁ a) x v =
      -omega q h₀ h₁ x ![rotationSection q h₀ h₁ a x,v] := by
  have hp := (projection_smooth q h₀ h₁ ℝ).mdifferentiable (by simp) x
  have he : mfderiv R L (a ∘ π₀) x v = 0 := by
    rw [mfderiv_comp x ha hp]
    exact (congrArg (mfderiv S L a (π₀ x)) hv).trans (map_zero _)
  refine (comoment_derivative_aux q h₀ h₁ (a ∘ π₀) x v (ha.comp x hp) he).trans ?_
  refine (comoment_derivative_aux q h₀ h₁ (fun _ => a (π₀ x)) x v
    mdifferentiableAt_const ?_).symm.trans (globalMu_hamiltonian q h₀ h₁ _ x v hv)
  rw [mfderiv_const]
  rfl

/-- The smooth Hamiltonian law for all admissible local fields, in the
precise sense of the general fiberwise comoment construction. -/
theorem rotationComoment_hamiltonian :
    (C).HamiltonianLaw (omega q h₀ h₁) := by
  intro r Y hY x hx
  let a := fiberSpeed q h₀ h₁ Y
  have ha : ContMDiffAt S L ∞ a (π₀ x) := fiberSpeed_smoothAt q h₀ h₁ Y hY x hx
  obtain ⟨hY',hμ⟩ := speed_near q h₀ h₁ Y hY x hx
  constructor
  · have hi : ContMDiffAt R R ∞ (id : X → X) x := contMDiffAt_id
    have h := (globalMu_smooth q h₀ h₁ (x,a (π₀ x))).comp x
      (hi.prodMk (ha.comp x (projection_smooth q h₀ h₁ ℝ x)))
    exact h.congr_of_eventuallyEq hμ
  · intro v hv
    have he := DFunLike.congr_fun (hμ.mfderiv_eq (I := R) (I' := L)) v
    refine he.trans ?_
    rw [hY'.eq_of_nhds]
    exact comoment_hamiltonian q h₀ h₁ a x (ha.mdifferentiableAt (by simp)) v hv

/-- The parallelism identity for an arbitrary local horizontal direction.
Both the field and the comoment are compared on the whole given fiber. -/
theorem rotationComoment_parallel_local (V : Torus → ℂ) {r : Torus}
    (hY : (C).Admissible Y r) (x : X) (hx : π₀ x ∈ (chartAt ℂ r).source)
    (hV : MDifferentiableAt S S V (π₀ x)) :
    let Z := mlieBracket R (kahlerLift q h₀ h₁ V) Y
    FiberComoment.along π₀ Z (π₀ x) ∈ (C).space (π₀ x) ∧
      mfderiv R L ((C).value Y) x (kahlerLift q h₀ h₁ V x) = (C).value Z x := by
  let a := fiberSpeed q h₀ h₁ Y
  let H := kahlerLift q h₀ h₁ V
  let Z := mlieBracket R H Y
  have ha : MDifferentiableAt S L a (π₀ x) :=
    (fiberSpeed_smoothAt q h₀ h₁ Y hY x hx).mdifferentiableAt (by simp)
  have hz (y : X) (hy : π₀ y = π₀ x) :
      Z y = rotationField q h₀ h₁ (speedDerivative V a (π₀ x)) y := by
    have hy' : π₀ y ∈ (chartAt ℂ r).source := hy.symm ▸ hx
    have he : H =ᶠ[𝓝 y] H := EventuallyEq.rfl
    refine (he.mlieBracket_vectorField_eq (speed_near q h₀ h₁ Y hY y hy').1).trans ?_
    refine (rotation_preserves q h₀ h₁ V a y (hy.symm ▸ hV) (hy.symm ▸ ha)).trans ?_
    rw [rotationSection,hy]
  obtain ⟨hm,he⟩ := fiber_value q h₀ h₁ Z x _ hz
  refine ⟨hm,Eq.trans ?_ he.symm⟩
  have hμ := (speed_near q h₀ h₁ Y hY x hx).2
  refine (DFunLike.congr_fun (hμ.mfderiv_eq (I := R) (I' := L)) (H x)).trans ?_
  exact comoment_parallel q h₀ h₁ V a x ha

theorem rotationComoment_parallel : (C).Parallel (metricConnection q h₀ h₁) := by
  intro r v Y hY x hx
  let V : Torus → ℂ := fun s => baseAxis r v s
  have he : V =ᶠ[𝓝 (π₀ x)] (fun _ => v) := by
    filter_upwards [(chartAt ℂ r).open_source.eventually_mem hx] with s hs
    exact base_axis r v hs
  have hV : MDifferentiableAt S S V (π₀ x) :=
    mdifferentiableAt_const.congr_of_eventuallyEq he
  exact rotationComoment_parallel_local q h₀ h₁ Y V hY x hx hV

/-- The zero base form represents the comoment of metric curvature. -/
theorem rotationComoment_represents :
    (C).Represents (metricConnection q h₀ h₁) (fun _ => 0) := by
  intro r a b x hx
  let Z := curvatureAxis (metricConnection q h₀ h₁) r a b
  have hz (y : X) (hy : π₀ y = π₀ x) : Z y = rotationField q h₀ h₁ 0 y := by
    refine (metricConnection_curvature_zero q h₀ h₁ r y (hy.symm ▸ hx) a b).trans ?_
    exact ((rotation_linear q h₀ h₁ y).mk' _).map_zero.symm
  obtain ⟨hm,he⟩ := fiber_value q h₀ h₁ Z x 0 hz
  refine ⟨hm,Eq.trans ?_ he.symm⟩
  exact (((globalMu_linear q h₀ h₁ x).mk' _).map_zero).symm

end NonlinearBKNMorphism.GraphDegree.Noncompact
