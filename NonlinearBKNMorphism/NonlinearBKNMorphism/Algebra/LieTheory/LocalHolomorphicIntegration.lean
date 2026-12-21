import NonlinearBKNMorphism.Geometry.ParallelTransport.ComplexFrobeniusChart
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the local Lie integration step in the auxiliary
complexification argument.

We use the identity charts to identify the Lie algebras with their
complex model spaces. The bracket is computed by differentiating the
left-invariant fields. We integrate the equation for the left-translated
differential using the holomorphic Frobenius theorem. Its construction
composes coordinate flows and applies the inverse function theorem.
The transverse coordinate of its inverse supplies the local uniqueness
argument for the multiplication law.
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry.ComplexODE

namespace NzLean.Algebra.LocalHolomorphicIntegration

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Neighborhoods

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma toNhd {f : X → Y} {x : X} {y : Y}
    (h : ContinuousAt f x) (e : f x = y) : Tendsto f (𝓝 x) (𝓝 y) := by
  rw [← e]
  exact h

private lemma firstLim (x : X) (y : Y) :
    Tendsto (fun p : X × Y => p.1) (𝓝 (x,y)) (𝓝 x) :=
  continuous_fst.continuousAt

private lemma secondLim (x : X) (y : Y) :
    Tendsto (fun p : X × Y => p.2) (𝓝 (x,y)) (𝓝 y) :=
  continuous_snd.continuousAt

private lemma splitNear {x : X} {y : Y} {P : X × Y → Prop}
    (h : ∀ᶠ p in 𝓝 (x,y), P p) :
    ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝 y, P (u,v) := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hs] with u hu
  filter_upwards [ht] with v hv
  exact hst (show (u,v) ∈ s ×ˢ t from ⟨hu,hv⟩)

private lemma nearEach {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds hx] with y hy
  exact Filter.mem_of_superset (ho.mem_nhds hy) hs

end Neighborhoods

section Evaluation

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private lemma evalD {A : X → Y →L[ℂ] Z} {x : X}
    (h : DifferentiableAt ℂ A x) (u : Y) :
    HasFDerivAt (fun z => A z u) ((fderiv ℂ A x).flip u) x := by
  simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const u x)

end Evaluation

section Coordinates

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coordinate of the group identity. The chart need not be centered. -/
def onePt (e : OpenPartialHomeomorph G E) : E := e 1

/-- Multiplication written in a single identity chart. -/
def mulCoord (e : OpenPartialHomeomorph G E) (p : E × E) : E :=
  e (e.symm p.1 * e.symm p.2)

def invCoord (e : OpenPartialHomeomorph G E) (x : E) : E :=
  e ((e.symm x)⁻¹)

/-- The derivative of multiplication in its second argument. -/
def vertical (e : OpenPartialHomeomorph G E) (p : E × E) : E →L[ℂ] E :=
  (fderiv ℂ (mulCoord e) p).comp
    ((0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E))

/-- In coordinates, this is the differential of left translation at one. -/
def frame (e : OpenPartialHomeomorph G E) (x : E) : E →L[ℂ] E :=
  vertical e (x,onePt e)

/-- The Lie bracket in the identity chart, with the left-invariant convention.
The field belonging to u is x ↦ frame e x u. At one its value is u,
as proved below, so this is precisely DY(X) - DX(Y) at one. -/
def leftBracket (e : OpenPartialHomeomorph G E) (u v : E) : E :=
  fderiv ℂ (frame e) (onePt e) u v - fderiv ℂ (frame e) (onePt e) v u

private def coframe (e : OpenPartialHomeomorph G E) (x : E) : E →L[ℂ] E :=
  vertical e (invCoord e x,x)

private abbrev RegularAtOne (e : OpenPartialHomeomorph G E) : Prop :=
  (1 : G) ∈ e.source ∧
  ContDiffAt ℂ 2 (mulCoord e) (onePt e,onePt e) ∧
  ContDiffAt ℂ 2 (invCoord e) (onePt e)

variable {e : OpenPartialHomeomorph G E}

private lemma oneMem (h : RegularAtOne e) : onePt e ∈ e.target :=
  e.map_source h.1

private lemma decodeOne (h : RegularAtOne e) : e.symm (onePt e) = 1 :=
  e.left_inv h.1

private lemma decodeLim (h : RegularAtOne e) :
    Tendsto e.symm (𝓝 (onePt e)) (𝓝 (1 : G)) :=
  toNhd (e.symm.continuousAt (oneMem h)) (decodeOne h)

private lemma rightNear (h : RegularAtOne e) :
    ∀ᶠ x in 𝓝 (onePt e), mulCoord e (x,onePt e) = x := by
  filter_upwards [e.open_target.mem_nhds (oneMem h)] with x hx
  change e (e.symm x * e.symm (onePt e)) = x
  rw [decodeOne h, mul_one, e.right_inv hx]

private lemma mulLim (h : RegularAtOne e) :
    Tendsto (mulCoord e) (𝓝 (onePt e,onePt e)) (𝓝 (onePt e)) :=
  toNhd h.2.1.continuousAt (rightNear h).self_of_nhds

private lemma mulSource [ContinuousMul G] (h : RegularAtOne e) :
    ∀ᶠ p in 𝓝 (onePt e,onePt e), e.symm p.1 * e.symm p.2 ∈ e.source := by
  have t : Tendsto (fun p : E × E => e.symm p.1 * e.symm p.2)
      (𝓝 (onePt e,onePt e)) (𝓝 ((1 : G) * 1)) :=
    ((decodeLim h).comp (firstLim (onePt e) (onePt e))).mul
      ((decodeLim h).comp (secondLim (onePt e) (onePt e)))
  rw [one_mul] at t
  exact t (e.open_source.mem_nhds h.1)

private lemma assocNear [ContinuousMul G] (h : RegularAtOne e) :
    ∀ᶠ p in 𝓝 (onePt e,onePt e),
      (fun z => mulCoord e (p.1,mulCoord e (p.2,z))) =ᶠ[𝓝 (onePt e)]
      (fun z => mulCoord e (mulCoord e p,z)) := by
  filter_upwards [mulSource h,
    (secondLim (onePt e) (onePt e)).eventually (splitNear (mulSource h))]
    with p hxy hy
  filter_upwards [hy] with z hyz
  change e (e.symm p.1 * e.symm (e (e.symm p.2 * e.symm z))) =
    e (e.symm (e (e.symm p.1 * e.symm p.2)) * e.symm z)
  rw [e.left_inv hyz, e.left_inv hxy, mul_assoc]

private lemma smoothNear (h : RegularAtOne e) :
    ∀ᶠ p in 𝓝 (onePt e,onePt e), ContDiffAt ℂ 2 (mulCoord e) p :=
  h.2.1.eventually (by norm_num)

private lemma smoothAxis (h : RegularAtOne e) :
    ∀ᶠ x in 𝓝 (onePt e), ContDiffAt ℂ 2 (mulCoord e) (x,onePt e) := by
  have t : Tendsto (fun x : E => (x,onePt e))
      (𝓝 (onePt e)) (𝓝 (onePt e,onePt e)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact t.eventually (smoothNear h)

private lemma sliceD {p : E × E} (hp : ContDiffAt ℂ 2 (mulCoord e) p) :
    HasFDerivAt (fun z => mulCoord e (p.1,z)) (vertical e p) p.2 := by
  rcases p with ⟨a,b⟩
  have di : HasFDerivAt (fun z : E => (a,z))
      ((0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have dm := (hp.differentiableAt (by norm_num)).hasFDerivAt
  have dc := dm.comp b di
  exact dc

private lemma verticalDiff {p : E × E} (hp : ContDiffAt ℂ 2 (mulCoord e) p) :
    DifferentiableAt ℂ (vertical e) p := by
  have d := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact d.clm_comp (hasFDerivAt_const
    ((0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)) p).differentiableAt

private lemma frameDiff (h : RegularAtOne e) :
    ∀ᶠ x in 𝓝 (onePt e), DifferentiableAt ℂ (frame e) x := by
  filter_upwards [smoothAxis h] with x hx
  have dp : DifferentiableAt ℂ (fun z : E => (z,onePt e)) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (onePt e) x)).differentiableAt
  exact (verticalDiff hx).comp x dp

private lemma frameOne (h : RegularAtOne e) :
    frame e (onePt e) = ContinuousLinearMap.id ℂ E := by
  have eq : (fun z => mulCoord e (onePt e,z)) =ᶠ[𝓝 (onePt e)] id := by
    filter_upwards [e.open_target.mem_nhds (oneMem h)] with z hz
    change e (e.symm (onePt e) * e.symm z) = z
    rw [decodeOne h, one_mul, e.right_inv hz]
  have d : HasFDerivAt (fun z => mulCoord e (onePt e,z))
      (frame e (onePt e)) (onePt e) := sliceD h.2.1
  exact d.fderiv.symm.trans (eq.fderiv_eq.trans (hasFDerivAt_id _).fderiv)

/-- Differentiating associativity proves left invariance throughout a
neighborhood, including the translated points used later. -/
private lemma transport [ContinuousMul G] (h : RegularAtOne e) :
    ∀ᶠ p in 𝓝 (onePt e,onePt e),
      ContDiffAt ℂ 2 (mulCoord e) p ∧
      ∀ u : E, vertical e p (frame e p.2 u) = frame e (mulCoord e p) u := by
  filter_upwards [smoothNear h,
    (secondLim (onePt e) (onePt e)).eventually (smoothAxis h),
    (secondLim (onePt e) (onePt e)).eventually (rightNear h),
    (mulLim h).eventually (smoothAxis h), assocNear h] with p hp hy hr hm ha
  have d : HasFDerivAt (fun z => mulCoord e (p.1,z)) (vertical e p)
      (mulCoord e (p.2,onePt e)) := by
    rw [hr]
    exact sliceD hp
  have dc := d.comp (onePt e) (sliceD hy)
  have eq := dc.fderiv.symm.trans (ha.fderiv_eq.trans (sliceD hm).fderiv)
  exact ⟨hp,fun u => DFunLike.congr_fun eq u⟩

private lemma coframeSpec [ContinuousMul G] [ContinuousInv G] (h : RegularAtOne e) :
    ∀ᶠ x in 𝓝 (onePt e), DifferentiableAt ℂ (coframe e) x ∧
      ∀ u : E, coframe e x (frame e x u) = u := by
  have hi0 : invCoord e (onePt e) = onePt e := by
    change e ((e.symm (onePt e))⁻¹) = e (1 : G)
    rw [decodeOne h, inv_one]
  have ti := toNhd h.2.2.continuousAt hi0
  have tp : Tendsto (fun x : E => (invCoord e x,x))
      (𝓝 (onePt e)) (𝓝 (onePt e,onePt e)) := ti.prodMk_nhds tendsto_id
  have td : Tendsto (fun x : E => (e.symm x)⁻¹)
      (𝓝 (onePt e)) (𝓝 ((1 : G)⁻¹)) := (decodeLim h).inv
  rw [inv_one] at td
  have si : ∀ᶠ x in 𝓝 (onePt e), ContDiffAt ℂ 2 (invCoord e) x :=
    h.2.2.eventually (by norm_num)
  filter_upwards [tp.eventually (transport h), si, td (e.open_source.mem_nhds h.1)]
    with x hx hi hs
  constructor
  · have chainRule (k : E → E × E) (dk : DifferentiableAt ℂ k x)
        (dv : DifferentiableAt ℂ (vertical e) (k x)) :
        DifferentiableAt ℂ (vertical e ∘ k) x :=
      dv.comp x dk
    exact chainRule (fun z => (invCoord e z,z))
      ((hi.differentiableAt (by norm_num)).prodMk (hasFDerivAt_id x).differentiableAt)
      (verticalDiff hx.1)
  · have eq : mulCoord e (invCoord e x,x) = onePt e := by
      change e (e.symm (e ((e.symm x)⁻¹)) * e.symm x) = e (1 : G)
      rw [e.left_inv hs, inv_mul_cancel]
    intro u
    have out := hx.2 u
    rw [eq, frameOne h] at out
    exact out

private lemma frameOnto [FiniteDimensional ℂ E] {x : E}
    (hi : ∀ u : E, coframe e x (frame e x u) = u) :
    Function.Surjective (frame e x) := by
  have inj : Function.Injective (frame e x) :=
    (show Function.LeftInverse (coframe e x) (frame e x) from hi).injective
  have equivalence (A : E →ₗ[ℂ] E) :
      Function.Injective A ↔ Function.Surjective A :=
    LinearMap.injective_iff_surjective
  exact (equivalence (frame e x).toLinearMap).mp inj

/-- The bracket of two left-invariant fields is left invariant.
The second derivatives of the translating map cancel by symmetry. -/
private lemma bracketNear [ContinuousMul G] (h : RegularAtOne e) :
    ∀ᶠ x in 𝓝 (onePt e), ∀ u v : E,
      fderiv ℂ (frame e) x (frame e x u) v -
        fderiv ℂ (frame e) x (frame e x v) u = frame e x (leftBracket e u v) := by
  have d0 := (frameDiff h).self_of_nhds
  filter_upwards [frameDiff h, smoothAxis h, rightNear h, splitNear (transport h)]
    with x dx hx hr ht
  let L : E → E := fun z => mulCoord e (x,z)
  have l0 : L (onePt e) = x := hr
  have dl : HasFDerivAt L (frame e x) (onePt e) := sliceD hx
  have ip : ContDiffAt ℂ 2 (fun z : E => (x,z)) (onePt e) := by fun_prop
  have sl : ContDiffAt ℂ 2 L (onePt e) := hx.comp (onePt e) ip
  have dd := ((sl.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have dx' : DifferentiableAt ℂ (frame e) (L (onePt e)) := by
    rw [l0]
    exact dx
  have key (u v : E) :
      fderiv ℂ (frame e) x (frame e x u) v =
        fderiv ℂ (fderiv ℂ L) (onePt e) u v +
          frame e x (fderiv ℂ (frame e) (onePt e) u v) := by
    have eq : (fun z => fderiv ℂ L z (frame e z v)) =ᶠ[𝓝 (onePt e)]
        (fun z => frame e (L z) v) := by
      filter_upwards [ht] with z hz
      have dz : HasFDerivAt L (vertical e (x,z)) z := sliceD hz.1
      rw [dz.fderiv]
      exact hz.2 v
    have d1 := dd.clm_apply (evalD d0 v)
    have d2 := (evalD dx' v).comp (onePt e) dl
    have de := d2.fderiv.symm.trans (eq.symm.fderiv_eq.trans d1.fderiv)
    simpa [l0, dl.fderiv, frameOne h, add_comm] using DFunLike.congr_fun de u
  intro u v
  rw [key u v, key v u, sl.isSymmSndFDerivAt (by norm_num) u v,
    leftBracket, map_sub]
  abel

end Coordinates

section HorizontalEquation

variable {G H E F : Type*}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The equation for the desired map is Dg(x) = liftForm (x,g(x)). -/
private def liftForm (e : OpenPartialHomeomorph G E) (f : OpenPartialHomeomorph H F)
    (B : E →L[ℂ] F) (p : E × F) : E →L[ℂ] F :=
  (frame f p.2).comp (B.comp (coframe e p.1))

variable {e : OpenPartialHomeomorph G E} {f : OpenPartialHomeomorph H F}

private lemma liftSpec (f : OpenPartialHomeomorph H F) (B : E →L[ℂ] F)
    {x : E} (hx : ∀ u : E, coframe e x (frame e x u) = u) (y : F) (u : E) :
    liftForm e f B (x,y) (frame e x u) = frame f y (B u) := by
  change frame f y (B (coframe e x (frame e x u))) = frame f y (B u)
  rw [hx u]

/-- Bracket preservation is exactly the vanishing of the bracket of
horizontal lifts of constant coordinate directions. -/
private lemma flatLift [ContinuousMul G] [ContinuousInv G] [ContinuousMul H]
    [FiniteDimensional ℂ E] (he : RegularAtOne e) (hf : RegularAtOne f)
    (B : E →L[ℂ] F)
    (hB : ∀ u v : E, B (leftBracket e u v) = leftBracket f (B u) (B v)) :
    ∀ᶠ p in 𝓝 (onePt e,onePt f), DifferentiableAt ℂ (liftForm e f B) p ∧
      ∀ u v : E,
        fderiv ℂ (liftForm e f B) p (u,liftForm e f B p u) v =
        fderiv ℂ (liftForm e f B) p (v,liftForm e f B p v) u := by
  let Γ := liftForm e f B
  have t1 := firstLim (onePt e) (onePt f)
  have t2 := secondLim (onePt e) (onePt f)
  have related : ∀ᶠ p in 𝓝 (onePt e,onePt f), ∀ u : E,
      Γ p (frame e p.1 u) = frame f p.2 (B u) :=
    (t1.eventually (coframeSpec he)).mono fun p hp u => liftSpec f B hp.2 p.2 u
  filter_upwards [t1.eventually (coframeSpec he), t1.eventually (frameDiff he),
    t2.eventually (frameDiff hf), t1.eventually (bracketNear he),
    t2.eventually (bracketNear hf), nearEach related] with p hc de df be bf rel
  have d1 : HasFDerivAt (fun q : E × F => q.1) (ContinuousLinearMap.fst ℂ E F) p :=
    (ContinuousLinearMap.fst ℂ E F).hasFDerivAt
  have d2 : HasFDerivAt (fun q : E × F => q.2) (ContinuousLinearMap.snd ℂ E F) p :=
    (ContinuousLinearMap.snd ℂ E F).hasFDerivAt
  have dΓ : DifferentiableAt ℂ Γ p :=
    (df.comp p d2.differentiableAt).clm_comp
      ((hasFDerivAt_const B p).differentiableAt.clm_comp
        (hc.1.comp p d1.differentiableAt))
  have rel0 := rel.self_of_nhds
  have step (u v : E) :
      fderiv ℂ Γ p (frame e p.1 u,Γ p (frame e p.1 u)) (frame e p.1 v) +
        Γ p (fderiv ℂ (frame e) p.1 (frame e p.1 u) v) =
      fderiv ℂ (frame f) p.2 (frame f p.2 (B u)) (B v) := by
    have eq : (fun q => Γ q (frame e q.1 v)) =ᶠ[𝓝 p]
        (fun q => frame f q.2 (B v)) := rel.mono fun _ hz => hz v
    have dl := dΓ.hasFDerivAt.clm_apply ((evalD de v).comp p d1)
    have dr := (evalD df (B v)).comp p d2
    have dh := dl.fderiv.symm.trans (eq.fderiv_eq.trans dr.fderiv)
    simpa [rel0 u, add_comm] using
      DFunLike.congr_fun dh (frame e p.1 u,Γ p (frame e p.1 u))
  refine ⟨dΓ,?_⟩
  intro w z
  obtain ⟨u,rfl⟩ := frameOnto hc.2 w
  obtain ⟨v,rfl⟩ := frameOnto hc.2 z
  have diff := congrArg₂ (fun r s : F => r - s) (step u v) (step v u)
  rw [add_sub_add_comm, ← map_sub, be u v, rel0 (leftBracket e u v),
    bf (B u) (B v), hB u v] at diff
  exact sub_eq_zero.mp (add_right_cancel (diff.trans (zero_add _).symm))

end HorizontalEquation

section Frobenius

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A horizontal graph through (a,d), together with a transverse first
integral K which characterizes this graph near (a,d). -/
private lemma graphAndIntegral (a : E) (d : F) (Γ : E × F → E →L[ℂ] F)
    (h : ∀ᶠ p in 𝓝 (a,d), DifferentiableAt ℂ Γ p ∧
      ∀ u v : E, fderiv ℂ Γ p (u,Γ p u) v = fderiv ℂ Γ p (v,Γ p v) u) :
    ∃ (g : E → F) (K : E × F → F), g a = d ∧
      (∀ᶠ x in 𝓝 a, HasFDerivAt g (Γ (x,g x)) x ∧ K (x,g x) = d) ∧
      (∀ᶠ p in 𝓝 (a,d), DifferentiableAt ℂ K p ∧
        (∀ u : E, fderiv ℂ K p (u,Γ p u) = 0) ∧
        (K p = d → g p.1 = p.2)) := by
  classical
  obtain ⟨W,hW,oW,hw⟩ := mem_nhds_iff.mp h
  have data (p : E × F) (hp : p ∈ W) :
      DifferentiableAt ℂ Γ p ∧
      ∀ u v : E, fderiv ℂ Γ p (u,Γ p u) v = fderiv ℂ Γ p (v,Γ p v) u := hW hp
  let coords : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hd (u : E) (p : E × F) (hp : p ∈ W) :
      HasFDerivAt (fun q => (u,Γ q u))
        ((0 : (E × F) →L[ℂ] E).prod ((fderiv ℂ Γ p).flip u)) p :=
    (hasFDerivAt_const u p).prodMk (evalD (data p hp).1 u)
  have commute (u v : E) (p : E × F) (hp : p ∈ W) :
      fderiv ℂ (fun q => (v,Γ q v)) p (u,Γ p u) =
        fderiv ℂ (fun q => (u,Γ q u)) p (v,Γ p v) := by
    rw [(hd v p hp).fderiv, (hd u p hp).fderiv]
    exact Prod.ext rfl ((data p hp).2 u v)
  have ex : Nonempty (HorizontalGraphChart Γ W (a,d)) := by
    apply exists_horizontalGraphChart coords Γ oW hw
    · intro i p hp
      unfold horizontalField
      exact (hd _ p hp).differentiableAt.differentiableWithinAt
    · intro i j p hp
      unfold horizontalField
      exact commute _ _ p hp
  obtain ⟨A⟩ := ex
  have hinv (p : E × F) (hp : p ∈ A.chart.target) (u : E) :
      fderiv ℂ A.chart.symm p (u,Γ p u) = (u,0) :=
    A.inverse_fderiv_horizontal hp u
  rcases A with ⟨c,h0,c0,_,dc,di,base,horiz⟩
  change ∀ p ∈ c.target, ∀ u : E, fderiv ℂ c.symm p (u,Γ p u) = (u,0) at hinv
  let j : E → E × F := fun x => (x - a,d)
  let g : E → F := fun x => (c (j x)).2
  let K : E × F → F := fun p => (c.symm p).2
  have j0 : j a = (0,d) := by simp [j]
  have cj : c (j a) = (a,d) := by
    rw [j0]
    exact c0
  have sj : j a ∈ c.source := by
    rw [j0]
    exact h0
  have tc : (a,d) ∈ c.target := cj ▸ c.map_source sj
  have dj (x : E) : HasFDerivAt j
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] F)) x :=
    ((hasFDerivAt_id x).sub_const a).prodMk (hasFDerivAt_const d x)
  refine ⟨g,K,congrArg Prod.snd cj,?_,?_⟩
  · filter_upwards [(dj a).continuousAt (c.open_source.mem_nhds sj)] with x hx
    have cx : c (j x) = (x,g x) := by
      refine Prod.ext ?_ rfl
      rw [base (j x) hx]
      change a + (x - a) = x
      abel
    constructor
    · have eq : (ContinuousLinearMap.snd ℂ E F).comp
          ((fderiv ℂ c (j x)).comp
            ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] F))) = Γ (x,g x) := by
        apply ContinuousLinearMap.ext
        intro u
        change (fderiv ℂ c (j x) (u,0)).2 = Γ (x,g x) u
        rw [horiz (j x) hx u, cx]
      rw [← eq]
      exact (ContinuousLinearMap.snd ℂ E F).hasFDerivAt.comp x
        ((dc (j x) hx).hasFDerivAt.comp x (dj x))
    · exact congrArg Prod.snd
        ((congrArg (fun z => c.symm z) cx.symm).trans (c.left_inv hx))
  · filter_upwards [c.open_target.mem_nhds tc] with p hp
    have dk : HasFDerivAt K
        ((ContinuousLinearMap.snd ℂ E F).comp (fderiv ℂ c.symm p)) p :=
      (ContinuousLinearMap.snd ℂ E F).hasFDerivAt.comp p (di p hp).hasFDerivAt
    refine ⟨dk.differentiableAt,?_,?_⟩
    · intro u
      rw [dk.fderiv]
      exact congrArg Prod.snd (hinv p hp u)
    · intro hk
      have hfirst := base (c.symm p) (c.map_target hp)
      rw [c.right_inv hp] at hfirst
      have eq : j p.1 = c.symm p := by
        refine Prod.ext ?_ hk.symm
        change p.1 - a = (c.symm p).1
        exact sub_eq_iff_eq_add.mpr (hfirst.trans (add_comm _ _))
      exact congrArg Prod.snd ((congrArg (fun z => c z) eq).trans (c.right_inv hp))

end Frobenius

section Constancy

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A common ball in the second variable ensures that constancy gives a
product neighborhood, uniformly in the first variable. -/
private lemma zeroOnProduct {a : E} {d : F} (Q : E × E → F) {P : E × E → Prop}
    (h0 : ∀ᶠ x in 𝓝 a, Q (x,a) = d)
    (hd : ∀ᶠ p in 𝓝 (a,a), (Q p = d → P p) ∧
      HasFDerivAt (fun z => Q (p.1,z)) (0 : E →L[ℂ] F) p.2) :
    ∀ᶠ p in 𝓝 (a,a), P p := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hd
  obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [(firstLim a a).eventually h0, (firstLim a a) hs,
    (secondLim a a) (Metric.ball_mem_nhds a hr)] with p hp hx hy
  have data (y : E) (h : y ∈ Metric.ball a r) :
      (Q (p.1,y) = d → P (p.1,y)) ∧
      HasFDerivAt (fun z => Q (p.1,z)) (0 : E →L[ℂ] F) y :=
    hst (show (p.1,y) ∈ s ×ˢ t from ⟨hx,hrt h⟩)
  have dif : DifferentiableOn ℂ (fun z => Q (p.1,z)) (Metric.ball a r) :=
    fun y h => (data y h).2.differentiableAt.differentiableWithinAt
  have zero : ∀ y ∈ Metric.ball a r, fderiv ℂ (fun z => Q (p.1,z)) y = 0 :=
    fun y h => (data y h).2.fderiv
  have eq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball a r).isPreconnected dif zero hy (Metric.mem_ball_self hr)
  exact (data p.2 hy).1 (eq.trans hp)

end Constancy

section Integration

variable {G H E F : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {e : OpenPartialHomeomorph G E} {f : OpenPartialHomeomorph H F}

private lemma integrateCoords (he : RegularAtOne e) (hf : RegularAtOne f)
    (B : E →L[ℂ] F)
    (hB : ∀ u v : E, B (leftBracket e u v) = leftBracket f (B u) (B v)) :
    ∃ g : E → F, g (onePt e) = onePt f ∧
      (∀ᶠ x in 𝓝 (onePt e), DifferentiableAt ℂ g x) ∧
      HasFDerivAt g B (onePt e) ∧
      (∀ᶠ p in 𝓝 (onePt e,onePt e),
        g (mulCoord e p) = mulCoord f (g p.1,g p.2)) := by
  obtain ⟨g,K,g0,hg,hK⟩ := graphAndIntegral (onePt e) (onePt f)
    (liftForm e f B) (flatLift he hf B hB)
  have dg : HasFDerivAt g B (onePt e) := by
    have eq : liftForm e f B (onePt e,g (onePt e)) = B := by
      apply ContinuousLinearMap.ext
      intro u
      have out := liftSpec f B ((coframeSpec he).self_of_nhds).2 (g (onePt e)) u
      rw [frameOne he] at out
      exact out.trans (by simp [g0, frameOne hf])
    have d := hg.self_of_nhds.1
    rw [eq] at d
    exact d
  refine ⟨g,g0,hg.mono (fun _ hx => hx.1.differentiableAt),dg,?_⟩
  let T : E × E → F × F := fun p => (g p.1,g p.2)
  let P : E × E → E × F := fun p => (mulCoord e p,mulCoord f (T p))
  have tg := toNhd dg.continuousAt g0
  have tT : Tendsto T (𝓝 (onePt e,onePt e)) (𝓝 (onePt f,onePt f)) :=
    (tg.comp (firstLim (onePt e) (onePt e))).prodMk_nhds
      (tg.comp (secondLim (onePt e) (onePt e)))
  have tP : Tendsto P (𝓝 (onePt e,onePt e)) (𝓝 (onePt e,onePt f)) :=
    (mulLim he).prodMk_nhds ((mulLim hf).comp tT)
  refine zeroOnProduct (a := onePt e) (d := onePt f) (fun q => K (P q)) ?_ ?_
  · filter_upwards [rightNear he, tg.eventually (rightNear hf), hg] with x hs ht hx
    change K (mulCoord e (x,onePt e),mulCoord f (g x,g (onePt e))) = onePt f
    rw [hs, g0, ht]
    exact hx.2
  · filter_upwards [transport he, tT.eventually (transport hf), tP.eventually hK,
      (secondLim (onePt e) (onePt e)).eventually hg,
      (secondLim (onePt e) (onePt e)).eventually (coframeSpec he),
      (mulLim he).eventually (coframeSpec he)] with q hs ht hk hy iy im
    refine ⟨hk.2.2,?_⟩
    have dp : HasFDerivAt (fun z => P (q.1,z))
        ((vertical e q).prod ((vertical f (T q)).comp
          (liftForm e f B (q.2,g q.2)))) q.2 :=
      (sliceD hs.1).prodMk ((sliceD ht.1).comp q.2 hy.1)
    have dz : (fderiv ℂ K (P q)).comp
        ((vertical e q).prod ((vertical f (T q)).comp
          (liftForm e f B (q.2,g q.2)))) = (0 : E →L[ℂ] F) := by
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨u,rfl⟩ := frameOnto iy.2 w
      change fderiv ℂ K (P q)
        (vertical e q (frame e q.2 u),
          vertical f (T q) (liftForm e f B (q.2,g q.2) (frame e q.2 u))) = 0
      have th : vertical f (T q) (frame f (g q.2) (B u)) =
          frame f (mulCoord f (T q)) (B u) := ht.2 (B u)
      rw [hs.2 u, liftSpec f B iy.2 (g q.2) u, th]
      have z := hk.2.1 (frame e (mulCoord e q) u)
      have eq : liftForm e f B (P q) (frame e (mulCoord e q) u) =
          frame f (mulCoord f (T q)) (B u) :=
        liftSpec f B im.2 (mulCoord f (T q)) u
      rw [eq] at z
      exact z
    rw [← dz]
    exact hk.1.hasFDerivAt.comp q.2 dp

end Integration

/-- Extract the coordinate regularity directly from the complex Lie group
operations. For a vector-space model the range of the model chart is univ. -/
private lemma chartFacts (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ G] :
    ContinuousMul G ∧ ContinuousInv G ∧ RegularAtOne (chartAt E (1 : G)) := by
  have cm : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1 * p.2) := by
    apply contMDiff_mul
  have ci : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun x : G => x⁻¹) := by
    apply contMDiff_inv
  refine ⟨⟨cm.continuous⟩,⟨ci.continuous⟩,mem_chart_source _ _,?_,?_⟩
  · have hd := (contMDiffAt_iff.mp (cm (1,1))).2
    have cd := hd.contDiffAt (by
      apply Filter.mem_of_superset Filter.univ_mem
      intro p _
      exact ⟨p,rfl⟩)
    change ContDiffAt ℂ ∞
      (fun p : E × E => chartAt E ((1 : G) * 1)
        ((chartAt E (1 : G)).symm p.1 * (chartAt E (1 : G)).symm p.2))
      (onePt (chartAt E (1 : G)),onePt (chartAt E (1 : G))) at cd
    rw [one_mul] at cd
    exact cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  · have hd := (contMDiffAt_iff.mp (ci 1)).2
    have cd := hd.contDiffAt (by
      apply Filter.mem_of_superset Filter.univ_mem
      intro p _
      exact ⟨p,rfl⟩)
    change ContDiffAt ℂ ∞
      (fun x : E => chartAt E ((1 : G)⁻¹) (((chartAt E (1 : G)).symm x)⁻¹))
      (onePt (chartAt E (1 : G))) at cd
    rw [inv_one] at cd
    exact cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

/-- Local integration of a complex Lie algebra homomorphism.

The tangent spaces at one are expressed in the chosen manifold charts.
The input is a complex-linear map preserving the left-invariant brackets
in these charts. Its continuity follows from finite dimension.
The differential conclusion is the chart expression for db at one.
The total function b represents its restriction to the open set U. -/
theorem exists_local_holomorphic_hom
    {E F S H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Group S] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) ∞ S] [LieGroup 𝓘(ℂ,E) ∞ S]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℂ,F) ∞ H] [LieGroup 𝓘(ℂ,F) ∞ H]
    (B : E →ₗ[ℂ] F)
    (hB : ∀ u v : E, B (leftBracket (chartAt E (1 : S)) u v) =
      leftBracket (chartAt F (1 : H)) (B u) (B v)) :
    ∃ (U : Set S) (b : S → H), IsOpen U ∧ (1 : S) ∈ U ∧
      (∀ x ∈ U, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b x) ∧
      b 1 = 1 ∧
      HasFDerivAt (fun z : E => chartAt F (1 : H) (b ((chartAt E (1 : S)).symm z)))
        (⟨B,B.continuous_of_finiteDimensional⟩ : E →L[ℂ] F) (chartAt E (1 : S) 1) ∧
      ∀ x y : S, x ∈ U → y ∈ U → x * y ∈ U → b (x * y) = b x * b y := by
  let e := chartAt E (1 : S)
  let f := chartAt F (1 : H)
  let L : E →L[ℂ] F := ⟨B,B.continuous_of_finiteDimensional⟩
  obtain ⟨ms,is,he⟩ := chartFacts E S
  obtain ⟨mh,_,hf⟩ := chartFacts F H
  letI : ContinuousMul S := ms
  letI : ContinuousInv S := is
  letI : ContinuousMul H := mh
  obtain ⟨g,g0,hg,dg,gm⟩ := integrateCoords (e := e) (f := f) he hf L hB
  let b : S → H := fun x => f.symm (g (e x))
  have b0 : b 1 = 1 := by
    change f.symm (g (onePt e)) = 1
    rw [g0, decodeOne hf]
  have te : Tendsto e (𝓝 (1 : S)) (𝓝 (onePt e)) := e.continuousAt he.1
  have tg := toNhd dg.continuousAt g0
  have img : ∀ᶠ z in 𝓝 (onePt e), g z ∈ f.target :=
    tg (f.open_target.mem_nhds (oneMem hf))
  have eq : (fun z => f (b (e.symm z))) =ᶠ[𝓝 (onePt e)] g := by
    filter_upwards [e.open_target.mem_nhds (oneMem he), img] with z hz hy
    change f (f.symm (g (e (e.symm z)))) = g z
    rw [e.right_inv hz, f.right_inv hy]
  have db : HasFDerivAt (fun z => f (b (e.symm z))) L (onePt e) :=
    dg.congr_of_eventuallyEq eq
  have chartForward : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (chartAt E (1 : S)) (chartAt E (1 : S)).source := by
    apply contMDiffOn_chart
  have chartBackward : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,F) ∞
      (chartAt F (1 : H)).symm (chartAt F (1 : H)).target := by
    apply contMDiffOn_chart_symm
  have hol : ∀ᶠ x in 𝓝 (1 : S), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b x := by
    filter_upwards [e.open_source.mem_nhds he.1, te.eventually hg, te.eventually img]
      with x hx dx hy
    have c1 : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e x :=
      chartForward.contMDiffAt (e.open_source.mem_nhds hx)
    have c2 : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g (e x) :=
      mdifferentiableAt_iff_differentiableAt.mpr dx
    have c3 : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ f.symm (g (e x)) :=
      chartBackward.contMDiffAt (f.open_target.mem_nhds hy)
    exact (c3.mdifferentiableAt (by simp)).comp x
      (c2.comp x (c1.mdifferentiableAt (by simp)))
  have localMul : ∀ᶠ p in 𝓝 ((1 : S),(1 : S)), b (p.1 * p.2) = b p.1 * b p.2 := by
    have t1 := firstLim (1 : S) (1 : S)
    have t2 := secondLim (1 : S) (1 : S)
    have te2 : Tendsto (fun p : S × S => (e p.1,e p.2))
        (𝓝 (1,1)) (𝓝 (onePt e,onePt e)) :=
      (te.comp t1).prodMk_nhds (te.comp t2)
    have tg2 : Tendsto (fun p : S × S => (g (e p.1),g (e p.2)))
        (𝓝 (1,1)) (𝓝 (onePt f,onePt f)) :=
      (tg.comp (te.comp t1)).prodMk_nhds (tg.comp (te.comp t2))
    filter_upwards [te2.eventually gm, tg2.eventually (mulSource hf),
      t1 (e.open_source.mem_nhds he.1), t2 (e.open_source.mem_nhds he.1)]
      with p hp ht hx hy
    have es : e (p.1 * p.2) = mulCoord e (e p.1,e p.2) := by
      change e (p.1 * p.2) = e (e.symm (e p.1) * e.symm (e p.2))
      rw [e.left_inv hx, e.left_inv hy]
    change f.symm (g (e (p.1 * p.2))) = f.symm (g (e p.1)) * f.symm (g (e p.2))
    rw [es, hp]
    exact f.left_inv ht
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp localMul
  have nb : {x : S | MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b x} ∩ (s ∩ t) ∈
      𝓝 (1 : S) := inter_mem hol (inter_mem hs ht)
  obtain ⟨U,hU,oU,h1⟩ := mem_nhds_iff.mp nb
  refine ⟨U,b,oU,h1,fun x hx => (hU hx).1,b0,db,?_⟩
  intro x y hx hy _
  exact hst (show (x,y) ∈ s ×ˢ t from ⟨(hU hx).2.1,(hU hy).2.2⟩)

end

end NzLean.Algebra.LocalHolomorphicIntegration
