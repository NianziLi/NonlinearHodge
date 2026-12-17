import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.ReducedLiftCoordinates
import ComplexFiberBundle.Geometry.ChernConnections.ReductionUnitaryCharts
import ComplexFiberBundle.Geometry.ChernConnections.UniquenessOfChernConnection
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "FiberMetric" => KahlerMetric Y.model Y.carrier
local instance realManifold (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)

open Complex ComplexConnections

def Direct (C : CompactLieInclusion H.model K H.carrier J)
    (Y : ComplexManifold.{0}) [MulAction H.carrier Y.carrier] : Prop :=
  ∀ b : LinearMap.range (tauK C Y), I • b.val ∈ LinearMap.range (tauK C Y) → b = 0

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem tauK_via_complex (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (a : K) :
    tauK C Y a = tauG H Y (tangentD ℝ K H.model (fun k => C.hom k) 1 a) := by
  funext y
  let r : H.carrier → Y.carrier := fun g => g • y
  let j : J → H.carrier := fun k => C.hom k
  have hj : MDifferentiableAt FJ 𝓘(ℝ,H.model) j 1 := (C.smooth 1).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℂ,H.model) 𝓘(ℂ,Y.model) r (j 1) :=
    (Q.actionHol (j 1,y)).comp (j 1)
      (show MDifferentiableAt 𝓘(ℂ,H.model)
        ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model)))
        (fun g : H.carrier => (g,y)) (j 1) from
        mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have he := (mfderiv_real_of_holomorphic hr).comp (1 : J) hj.hasMFDerivAt
  have eq := congrArg (fun f : K →L[ℝ] Y.model => f a) he.mfderiv
  have hj1 : j 1 = 1 := map_one C.hom
  rw [hj1] at eq
  exact congrArg Neg.neg eq

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem direct_of_injective
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J)
    (hinj : Function.Injective (tauG H Y)) : Direct C Y := by
  rintro ⟨b,a,rfl⟩ ⟨c,hc⟩
  change tauK C Y c = I • tauK C Y a at hc
  let j := tangentD ℝ K H.model (fun k => C.hom k) 1
  rw [tauK_via_complex Q C c,tauK_via_complex Q C a,← map_smul] at hc
  have he : j c = I • j a := hinj hc
  have hz : (c,(0 : K)) = (0,a) := by
    apply C.realForm.injective
    change j c + I • j 0 = j 0 + I • j a
    rw [he,map_zero,smul_zero,add_zero,zero_add]
  have hza : a = 0 := (congrArg Prod.snd hz).symm
  apply Subtype.ext
  exact (congrArg (tauK C Y) hza).trans (map_zero _)

def ReducedFrame.velocity (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (s : S.carrier) : S.model →ₗ[ℝ] (Y.carrier → Y.model) :=
  (tauK C Y).comp (((AK.form (F.σ s)).comp (tangentD ℝ S.model D F.σ s)).toLinearMap)

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem ReducedFrame.velocity_mem (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (s : S.carrier) (b : S.model) :
    F.velocity AK s b ∈ LinearMap.range (tauK C Y) :=
  ⟨AK.form (F.σ s) (tangentD ℝ S.model D F.σ s b),rfl⟩

def canonicalGraph (X : ComplexManifold.{0}) : X.carrier → Set (X.model × X.model) :=
  fun _ => {u | u.1 + I • u.2 = 0}

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem ReducedFrame.vert (F : ReducedFrame Q i) (x : X.carrier)
    (hx : x ∈ F.chart.map.source) (w : Y.model) :
    let L : (S.model × Y.model) →L[ℝ] X.model := mfderiv IP IX F.chart.map.symm (F.chart.map x)
    L (0,I • w) = I • L (0,w) := by
  let s := (F.chart.map x).1
  let y := (F.chart.map x).2
  let p := i.inc (F.σ s)
  let r := fun z : Y.carrier => Q.q (p,z)
  let t := fun z : Y.carrier => (s,z)
  have ht : MDifferentiableAt IY IP t y := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hr : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model) r y :=
    (Q.holQ (p,y)).comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have he : F.chart.map.symm ∘ t = r := by
    apply funext
    exact F.inv s ((F.chart.target_iff _).mp (F.chart.map.map_source hx))
  have hF : MDifferentiableAt IP IX F.chart.map.symm (t y) :=
    F.chart.inverse_differentiableAt (F.chart.map.map_source hx)
  have h := mfderiv_comp y hF ht
  rw [he,(mfderiv_real_of_holomorphic hr).mfderiv] at h
  let L : (S.model × Y.model) →L[ℝ] X.model := mfderiv IP IX F.chart.map.symm (F.chart.map x)
  let d : Y.model →L[ℂ] X.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model) r y
  have hL (u : Y.model) : d u = L (0,u) := by
    have hv : mfderiv IY IP t y u = (0,u) := by
      have ha := tangentMap_prod_right (I := IS) (I' := IY) (x₀ := s)
        (p := (⟨y,u⟩ : TangentBundle IY Y.carrier))
      exact congrArg (fun z : TangentBundle IP (S.carrier × Y.carrier) =>
        (show S.model × Y.model from z.snd)) ha
    change (d.restrictScalars ℝ) u = L (0,u)
    exact (congrArg (fun A : Y.model →L[ℝ] X.model => A u) h).trans (congrArg L hv)
  change L (0,I • w) = I • L (0,w)
  rw [← hL,← hL,map_smul]
open private antiShift antiShift_eval liftLie
  from ComplexFiberBundle.Geometry.ChernConnections.UniquenessOfChernConnection

def dolbeaultPart {B V Z : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (L : B →ₗ[ℝ] (Z → V)) :=
  antiShift L

section Wirtinger

variable {B V Z : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem graph_iff
    (M : Z →L[ℝ] B × V) (L : (B × V) →L[ℝ] Z) (h : B →ₗ[ℂ] Z)
    (r : B → V) (ml : ∀ z, M (L z) = z) (lm : ∀ z, L (M z) = z)
    (vert : ∀ w, L (0,I • w) = I • L (0,w))
    (hor : ∀ b, M (h b) = (b,r b)) (x y : Z) :
    x + I • y = 0 ↔
      (M x).1 + I • (M y).1 = 0 ∧
      (M x).2 + I • (M y).2 = r (M x).1 + I • r (M y).1 := by
  let v := fun a : Z => (M a).2 - r (M a).1
  have decom (a : Z) : a = h (M a).1 + L (0,v a) := by
    apply (show Function.LeftInverse L M from lm).injective
    rw [map_add,hor,ml]
    exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  let u := (M x).1 + I • (M y).1
  let w := v x + I • v y
  have he : x + I • y = h u + L (0,w) := by
    have h0 : ((0 : B),w) = (0,v x) + (0,I • v y) := Prod.ext (zero_add _).symm rfl
    rw [h0,map_add L,vert]
    change _ = h ((M x).1 + I • (M y).1) + _
    rw [map_add,map_smul]
    calc
      _ = h (M x).1 + L (0,v x) + I • (h (M y).1 + L (0,v y)) :=
        congrArg₂ (fun a b => a + I • b) (decom x) (decom y)
      _ = _ := by rw [smul_add]; abel
  have hw : w = (M x).2 + I • (M y).2 - (r (M x).1 + I • r (M y).1) := by
    unfold w v
    rw [smul_sub]
    abel
  have hww : (M x).2 + I • (M y).2 = r (M x).1 + I • r (M y).1 ↔ w = 0 := by
    rw [hw, sub_eq_zero]
  rw [he,hww]
  change _ ↔ u = 0 ∧ w = 0
  constructor
  · intro hz
    have heq := congrArg M hz
    rw [map_add,hor,ml,map_zero] at heq
    have hu : u = 0 := by simpa using congrArg Prod.fst heq
    have hz' : L (0,w) = 0 := by simpa [hu] using hz
    have he' := congrArg M hz'
    rw [ml,map_zero] at he'
    exact ⟨hu,congrArg Prod.snd he'⟩
  · rintro ⟨hu,hw'⟩
    rw [hu,hw',map_zero,show ((0:B),(0:V)) = 0 from rfl,map_zero,zero_add]

end Wirtinger

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem anti_mem (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (s : S.carrier) (c : Conj S.model) :
    dolbeaultPart (F.velocity AK s) c ∈ ComplexSpan (LinearMap.range (tauK C Y)) :=
  ⟨(⟨_,Submodule.smul_mem _ (1/2:ℝ) (F.velocity_mem AK s (ofConj c))⟩,
    ⟨_,Submodule.smul_mem _ (1/2:ℝ) (F.velocity_mem AK s (I • ofConj c))⟩),rfl⟩

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem real_from_anti (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (direct : Direct C Y) (s : S.carrier) (b : S.model) :
    let K' := LinearMap.range (tauK C Y)
    let u : ComplexSpan K' := ⟨_,anti_mem F AK s (toConj b)⟩
    (conjugate K' direct u).val + u.val = F.velocity AK s b := by
  intro K' u
  let a : K' := ⟨_,Submodule.smul_mem _ (1/2:ℝ) (F.velocity_mem AK s b)⟩
  let e : K' := ⟨_,Submodule.smul_mem _ (1/2:ℝ) (F.velocity_mem AK s (I • b))⟩
  have he : u = split K' direct (a,e) := rfl
  unfold Direct at direct
  rw [he,conjugate_split]
  change a.val + I • (-e.val) + (a.val + I • e.val) = _
  rw [smul_neg]
  have h : a.val + -(I • e.val) + (a.val + I • e.val) = a.val + a.val := by abel
  rw [h,← two_smul ℝ]
  change (2:ℝ) • ((1/2:ℝ) • F.velocity AK s b) = _
  rw [smul_smul]
  norm_num

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem ReducedFrame.representsCanonical (F : ReducedFrame Q i)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) :
    F.chart.RepresentsGraph (fun s b => ⟨_,anti_mem F AK s (toConj b)⟩)
      (canonicalGraph X) := by
  intro x hx u v
  let M : X.model →L[ℝ] (S.model × Y.model) := mfderiv IX IP F.chart.map x
  let L : (S.model × Y.model) →L[ℝ] X.model := mfderiv IP IX F.chart.map.symm (F.chart.map x)
  let B := F.velocity AK (Q.f x)
  let y := (F.chart.map x).2
  let r := fun b : S.model => B b y
  have eq := graph_iff M L (associatedFamily Q A x).val r (F.chart.deriv_inverse_right hx)
    (F.chart.deriv_inverse_left hx) (F.vert x hx) (F.associated_coordinates A AK hA x hx) u v
  change u + I • v = 0 ↔ (M u).1 + I • (M v).1 = 0 ∧
    (M u).2 + I • (M v).2 = dolbeaultPart B (toConj ((M u).1 - I • (M v).1)) y
  rw [eq]
  apply and_congr_right
  intro hb
  unfold dolbeaultPart
  rw [antiShift_eval B _ _ hb]
  rfl

theorem associated_pure (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (x : X.carrier) (b : S.model) :
    ((1/2:ℝ) • (associatedFamily Q A x).val b,
      (1/2:ℝ) • (associatedFamily Q A x).val (I • b)) ∈ canonicalGraph X x := by
  let L : S.model →ₗ[ℂ] X.model := (associatedFamily Q A x).val
  change (1/2:ℝ) • L b + I • ((1/2:ℝ) • L (I • b)) = 0
  rw [map_smul,smul_comm I (1/2:ℝ),smul_smul I I,I_mul_I,neg_one_smul,
    smul_neg,add_neg_cancel]
omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
private theorem smooth_one_on_tangent (α : R → D → K) (hα : SmoothOne D K α)
    (w : TangentBundle IR R) :
    ContMDiffAt (ModelWithCorners.tangent IR) FJ ∞
      (fun z : TangentBundle IR R => α z.proj z.snd) w := by
  rw [contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_contDiffAt.mpr
  let c := chartAt D w.proj
  let z₀ : D × D := extChartAt (ModelWithCorners.tangent IR) w w
  have h : ContDiffAt ℝ ∞ (fun z : D × D =>
      α (c.symm z.1) (tangentD ℝ D D c.symm z.1 z.2)) z₀ := hα w.proj z₀.2
  apply h.congr_of_eventuallyEq
  have hm : z₀.1 ∈ c.target := c.map_source (mem_chart_source D w.proj)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hm)]
    with z hz
  have he := tangentMap_chart_symm (p := w) (q := (⟨z.1,z.2⟩ : TangentBundle IR D)) hz
  exact congrArg (fun t : TangentBundle IR R => α t.proj t.snd) he.symm

omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R]
    [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem ReducedFrame.smooth_potential (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (v : TangentBundle IS S.carrier) (hv : v.proj ∈ F.chart.base) :
    ContMDiffAt TS FJ ∞ (fun w : TangentBundle IS S.carrier =>
      AK.form (F.σ w.proj) (tangentD ℝ S.model D F.σ w.proj w.snd)) v := by
  have h := F.smooth.contMDiffAt (F.open_base.mem_nhds hv)
  have ht : ContMDiffAt TS (ModelWithCorners.tangent IR) ∞ (tangentMap IS IR F.σ) v :=
    h.contMDiffAt_tangentMap (by simp)
  exact (smooth_one_on_tangent (fun r u => AK.form r u) AK.smoothForm
    (tangentMap IS IR F.σ v)).comp v ht

local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "HTY" => (ModelWithCorners.tangent JY)
open Complex ComplexConnections

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
theorem ReducedFrame.velocity_smooth (F : ReducedFrame Q i)
    (m : FiberMetric) (hm : IsometricAction C m) (AK : PrincipalConnection i.bundle) :
    ContMDiffOn IA TY ∞ (fun t : TangentBundle IS S.carrier × Y.carrier =>
      (⟨t.2,F.velocity AK t.1.proj t.1.snd t.2⟩ : TangentBundle IY Y.carrier))
      {t | (t.1.proj,t.2) ∈ F.chart.map.target} := by
  let e := Module.finBasis ℝ K
  let a (t : TangentBundle IS S.carrier × Y.carrier) :=
    AK.form (F.σ t.1.proj) (tangentD ℝ S.model D F.σ t.1.proj t.1.snd)
  let v (j : Fin (Module.finrank ℝ K)) := tauK C Y (e j)
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_snd,?_⟩
  have hp' : p.1.proj ∈ F.chart.base := (F.chart.target_iff _).mp hp
  have ha : ContMDiffAt IA FJ ∞ a p :=
    (F.smooth_potential AK p.1 hp').comp p contMDiffAt_fst
  let u (j : Fin (Module.finrank ℝ K)) (t : TangentBundle IS S.carrier × Y.carrier) :=
    tangentCoordChange IY t.2 p.2 t.2 (v j t.2)
  have hu (j) : ContMDiffAt IA IY ∞ (u j) p := by
    have hh := (tauK_fields Q C m hm ⟨v j, e j, rfl⟩).1
    have hs := holomorphic_field_smooth_real (v j) (Canonical.sectionRegular hh)
    have he := (Bundle.contMDiffAt_totalSpace_iff.mp (hs p.2)).2
    exact he.comp p contMDiffAt_snd
  let coef (j : Fin (Module.finrank ℝ K)) := LinearMap.toContinuousLinearMap (e.coord j)
  have hc (j) : ContMDiffAt IA 𝓘(ℝ,ℝ) ∞ (fun t => coef j (a t)) p :=
    ((coef j).contDiff.contMDiff.contMDiffAt).comp p ha
  have hs : ContMDiffAt IA IY ∞ (fun t => ∑ j, coef j (a t) • u j t) p :=
    ContMDiffAt.sum (fun j _ => (hc j).smul (hu j))
  apply hs.congr_of_eventuallyEq
  filter_upwards with t
  have heq : tauK C Y (a t) = ∑ j, coef j (a t) • v j := by
    simpa only [map_sum,map_smul] using!
      (congrArg (tauK C Y) (e.sum_repr (a t))).symm
  change tangentCoordChange IY t.2 p.2 t.2 (tauK C Y (a t) t.2) = _
  rw [heq]
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,u]

section
omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

def ReducedFrame.plus (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (s : S.carrier) (b : S.model) : Y.carrier → Y.model :=
  (1/2:ℝ) • F.velocity AK s b + I • (-((1/2:ℝ) • F.velocity AK s (I • b)))

theorem ReducedFrame.relative (F : ReducedFrame Q i) (m : FiberMetric)
    (hm : IsometricAction C m) (AK : PrincipalConnection i.bundle)
    (s : S.carrier) (b : S.model) : ContMDiff JY HTY ∞
    (fun z => (⟨z, F.plus AK s b z⟩ : TangentBundle JY Y.carrier)) := by
  let V := LinearMap.range (tauK C Y)
  let v : V := ⟨_,V.smul_mem (1/2:ℝ) (F.velocity_mem AK s b)⟩
  let w : V := -⟨_,V.smul_mem (1/2:ℝ) (F.velocity_mem AK s (I • b))⟩
  apply Canonical.sectionRegular
  intro e z hz
  have hv := (tauK_fields Q C m hm v).1 e z hz
  have hw := (tauK_fields Q C m hm w).1 e z hz
  apply (hv.add (hw.const_smul I)).congr_of_eventuallyEq
  filter_upwards [e.map.open_target.mem_nhds hz] with t ht
  let y := e.map.symm t
  let d : Y.model →L[ℝ] Y.model := mfderiv IY IY e.map y
  have h := (mfderiv_real_of_holomorphic (e.holomorphic _ (e.map.map_target ht))).mfderiv
  change d (v.val y + I • w.val y) = d (v.val y) + I • d (w.val y)
  rw [map_add]
  have heq : d = (show Y.model →L[ℂ] Y.model from mfderiv JY JY e.map y).restrictScalars ℝ := h
  rw [heq]
  exact congrArg (fun a => (mfderiv JY JY e.map y (v.val y) : Y.model) + a)
    (map_smul (show Y.model →L[ℂ] Y.model from mfderiv JY JY e.map y) I (w.val y))

theorem ReducedFrame.inducedBlock (F : ReducedFrame Q i) (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK) (x : X.carrier)
    (hx : x ∈ F.chart.map.source) (b : S.model) :
    let L : S.model →ₗ[ℂ] X.model := (associatedFamily Q A x).val
    let d : X.model →L[ℝ] (S.model × Y.model) := mfderiv IX IP F.chart.map x
    let y := (F.chart.map x).2
    complexifiedValue (d ((1/2:ℝ) • L b)) (d (-((1/2:ℝ) • L (I • b)))) =
      ((b,F.plus AK (Q.f x) b y),
       toConj (0,dolbeaultPart (F.velocity AK (Q.f x)) (toConj b) y)) := by
  intro L d y
  have hd (u : S.model) : d (L u) = (u,F.velocity AK (Q.f x) u y) :=
    F.associated_coordinates A AK hA x hx u
  rw [map_smul,map_neg,map_smul,hd,hd]
  apply Prod.ext
  · apply Prod.ext
    · change (1/2:ℝ) • b + I • (-((1/2:ℝ) • (I • b))) = b
      rw [smul_neg,smul_comm I (1/2:ℝ),smul_smul I I,I_mul_I,neg_one_smul,smul_neg,
        neg_neg,← two_smul ℝ,smul_smul]
      norm_num
    · rfl
  · apply congrArg toConj
    apply Prod.ext
    · change (1/2:ℝ) • b - I • (-((1/2:ℝ) • (I • b))) = 0
      rw [smul_neg,smul_comm I (1/2:ℝ),smul_smul I I,I_mul_I,neg_one_smul,smul_neg,
        neg_neg,sub_self]
    · let B := F.velocity AK (Q.f x)
      change (1/2:ℝ) • B b y - I • (-((1/2:ℝ) • B (I • b) y)) =
        (1/2:ℝ) • B b y + I • ((1/2:ℝ) • B (I • b) y)
      rw [smul_neg,sub_neg_eq_add]

end

section
omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J]
  [IsManifold 𝓘(ℝ,K) ∞ J] [FiniteDimensional ℝ D] [T2Space R]
  [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
theorem projection_bundle
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (onto : Function.Surjective Q.f) :
    NzLean.RelativelyKahlerFibrations.Definition41.IsSmoothBundleProjection
      (E := X.model) (B := S.model) (V := Y.model) (Y := Y.carrier) Q.f := by
  refine ⟨realManifold X,realManifold S,realManifold Y,onto,smooth_projection Q,?_⟩
  intro s
  obtain ⟨a,ha⟩ := reduced_covers Q i s
  let F := a.chart
  refine ⟨F.base,ha,a.open_base,fun x => (F.map x).2,F.map.symm,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := F.smooth x ((F.source_iff x).mpr hx)
    exact (h.snd).mono fun w hw => (F.source_iff w).mpr hw
  · exact F.map.continuousOn_symm.mono fun p hp => (F.target_iff p).mpr hp
  · intro t ht y
    have h : ContMDiffAt IP IX ∞ F.map.symm (t,y) :=
      F.inverse_smooth.contMDiffAt
        (F.map.open_target.mem_nhds ((F.target_iff (t,y)).mpr ht))
    apply contDiffWithinAt_univ.mp
    simpa [mfld_simps] using! (contMDiffAt_iff.mp h).2
  · intro x hx
    have hh := (F.source_iff x).mpr hx
    rw [← F.over x hh]
    exact F.map.left_inv hh
  · intro t ht y
    have hy := (F.target_iff (t,y)).mpr ht
    rw [← F.over _ (F.map.map_target hy)]
    exact F.map.right_inv hy

def unitaryCharts (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (m : FiberMetric) (hm : IsometricAction C m)
    (onto : Function.Surjective Q.f) :
    UnitaryCharts (E := X.model) (B := S.model) Q.f m where
  projection := projection_bundle Q i onto
  frames := Set.range (fun F : ReducedFrame Q i => F.chart)
  open_base := by
    rintro ⟨_,a,rfl⟩
    exact a.open_base
  holomorphic := by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ s hs
    exact reduced_hol a b hs
  isometry := by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ s hs y u v
    exact reduced_isometry hm a b hs y u v

def unitaryAtlas (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (m : FiberMetric) (hm : IsometricAction C m)
    (onto : Function.Surjective Q.f) :
    UnitaryAtlas (unitaryCharts Q i m hm onto) (ReducedFrame Q i) where
  frame F := ⟨F.chart,F,rfl⟩
  covers := reduced_covers Q i

theorem reduction_change_compatible
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (m : FiberMetric) (hm : IsometricAction C m)
    (onto : Function.Surjective Q.f) (L : Symmetries m)
    (hL : L.space = LinearMap.range (tauK C Y))
    (a b : (unitaryCharts Q i m hm onto).frames) :
    CompatibleOn a.val b.val L.space := by
  obtain ⟨a',ha⟩ : ∃ a' : ReducedFrame Q i, a'.chart = a.val := a.property
  obtain ⟨b',hb⟩ : ∃ b' : ReducedFrame Q i, b'.chart = b.val := b.property
  rw [← ha,← hb,hL]
  exact reduced_compatible a' b'

theorem reduction_atlases
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (m : FiberMetric) (hm : IsometricAction C m)
    (onto : Function.Surjective Q.f) (L : Symmetries m)
    (hL : L.space = LinearMap.range (tauK C Y))
    {ι κ : Type*} (U : UnitaryAtlas (unitaryCharts Q i m hm onto) ι)
    (W : UnitaryAtlas (unitaryCharts Q i m hm onto) κ) :
    ∃ hU : KCompatible L U, ∃ hW : KCompatible L W,
      EquivalentKCompatibleAtlases L ⟨U,hU⟩ ⟨W,hW⟩ := by
  have t := reduction_change_compatible Q i m hm onto L hL
  exact ⟨fun x y => t (U.frame x) (U.frame y),
    fun x y => t (W.frame x) (W.frame y),
    fun x y => ⟨t (U.frame x) (W.frame y),t (W.frame y) (U.frame x)⟩⟩

end

open ComplexFiberBundle.Geometry.ChernConnections.Canonical
omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
theorem ReducedFrame.preservesOmega (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (m : FiberMetric) (hm : IsometricAction C m) (s : S.carrier) (b : S.model) :
    PreservesOmega m (F.velocity AK s b) := by
  obtain ⟨hh,hk⟩ := tauK_fields Q C m hm ⟨_,F.velocity_mem AK s b⟩
  intro e z hz u w
  have hd := ((hh e z hz).hasFDerivAt.restrictScalars ℝ).fderiv
  have hJ : fderiv ℝ (fieldIn e (F.velocity AK s b)) z (Complex.I • u) =
      Complex.I • fderiv ℝ (fieldIn e (F.velocity AK s b)) z u := by
    rw [hd]
    exact map_smul (fderiv ℂ (fieldIn e (F.velocity AK s b)) z) Complex.I u
  dsimp only
  rw [← hJ]
  exact hk e z hz (Complex.I • u) w

def ReducedFrame.chartField (F : ReducedFrame Q i) (AK : PrincipalConnection i.bundle)
    (v : S.model → TangentBundle IS S.carrier) (e : FiberCoordinate Y.model Y.carrier) (q : S.model × Y.model) : Y.model :=
  fieldIn e (F.velocity AK (v q.1).proj (v q.1).snd) q.2

theorem ReducedFrame.chartField_diff (F : ReducedFrame Q i)
    (AK : PrincipalConnection i.bundle)
    (hreg : ContMDiffOn IA TY ∞
      (fun t : TangentBundle IS S.carrier × Y.carrier =>
        (⟨t.2,F.velocity AK t.1.proj t.1.snd t.2⟩ : TangentBundle IY Y.carrier))
      {t | (t.1.proj,t.2) ∈ F.chart.map.target})
    (v : S.model → TangentBundle IS S.carrier) (e : FiberCoordinate Y.model Y.carrier) (p : S.model × Y.model)
    (hv : ContMDiffAt IS TS ∞ v p.1) (hz : p.2 ∈ e.map.target)
    (hp : (v p.1).proj ∈ F.chart.base) :
    DifferentiableAt ℝ (F.chartField AK v e) p := by
  let Z := {t : TangentBundle IS S.carrier × Y.carrier | (t.1.proj,t.2) ∈ F.chart.map.target}
  have ho : IsOpen Z := F.chart.map.open_target.preimage
    (((FiberBundle.continuous_proj S.model (TangentSpace IS)).comp continuous_fst).prodMk continuous_snd)
  let t : S.model × Y.model → TangentBundle IS S.carrier × Y.carrier := fun q => (v q.1,e.map.symm q.2)
  let R : TangentBundle IS S.carrier × Y.carrier → TangentBundle IY Y.carrier := fun r =>
    ⟨r.2,F.velocity AK r.1.proj r.1.snd r.2⟩
  have hp' : t p ∈ Z := (F.chart.target_iff _).mpr hp
  have hfst : ContMDiffAt 𝓘(ℝ,S.model × Y.model) IS ∞ Prod.fst p := contDiff_fst.contMDiff p
  have hsnd : ContMDiffAt 𝓘(ℝ,S.model × Y.model) IY ∞ Prod.snd p := contDiff_snd.contMDiff p
  have ht : ContMDiffAt 𝓘(ℝ,S.model × Y.model) IA ∞ t p :=
    (hv.comp p hfst).prodMk ((e.inverse_smooth _ hz).comp p hsnd)
  have hr : ContMDiffAt IA TY ∞ R (t p) := hreg.contMDiffAt (ho.mem_nhds hp')
  have hd : ContMDiffAt TY TY ∞ (tangentMap IY IY e.map) (R (t p)) :=
    (e.smooth _ (e.map.map_target hz)).contMDiffAt_tangentMap (by simp)
  have hg := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Y.model IY).contMDiffAt.comp p
    (hd.comp p (hr.comp p ht))
  exact (contMDiffAt_iff_contDiffAt.mp hg).differentiableAt (by simp)

theorem ReducedFrame.preservesOnVerticalFields (F : ReducedFrame Q i)
    (AK : PrincipalConnection i.bundle) (m : FiberMetric) (hm : IsometricAction C m)
    (hreg : ContMDiffOn IA TY ∞
      (fun t : TangentBundle IS S.carrier × Y.carrier =>
        (⟨t.2,F.velocity AK t.1.proj t.1.snd t.2⟩ : TangentBundle IY Y.carrier))
      {t | (t.1.proj,t.2) ∈ F.chart.map.target})
    (v : S.model → TangentBundle IS S.carrier) (e : FiberCoordinate Y.model Y.carrier) (p : S.model × Y.model)
    (hv : ContMDiffAt IS TS ∞ v p.1) (hz : p.2 ∈ e.map.target)
    (hp : (v p.1).proj ∈ F.chart.base)
    (b : S.model → S.model) (hb : DifferentiableAt ℝ b p.1)
    (L N : S.model × Y.model → Y.model) (hL : DifferentiableAt ℝ L p) (hN : DifferentiableAt ℝ N p) :
    let Z := fun q : S.model × Y.model => (b q.1,F.chartField AK v e q)
    UnitaryProduct.lieDerivativeOnVerticalFields
      (fiberTensor m e (ContinuousLinearMap.id ℝ Y.model)) Z L N p = 0 ∧
    UnitaryProduct.lieDerivativeOnVerticalFields
      (fiberTensor m e ((Complex.I • ContinuousLinearMap.id ℂ Y.model).restrictScalars ℝ))
      Z L N p = 0 := by
  have hA := F.chartField_diff AK hreg v e p hv hz hp
  obtain ⟨_,hg⟩ := tauK_fields Q C m hm ⟨_,F.velocity_mem AK (v p.1).proj (v p.1).snd⟩
  have hω := F.preservesOmega AK m hm (v p.1).proj (v p.1).snd
  constructor
  · apply liftLie hA b hb L N hL hN _ (fiberTensor_diff m e _ _ hz)
    intro u w
    unfold UnitaryProduct.lieDerivative VectorField.lieBracket
    simp only [fderiv_const_apply, zero_apply, zero_sub,
      map_neg, neg_apply, sub_neg_eq_add]
    exact hg e p.2 hz u w
  · apply liftLie hA b hb L N hL hN _ (fiberTensor_diff m e _ _ hz)
    intro u w
    unfold UnitaryProduct.lieDerivative VectorField.lieBracket
    simp only [fderiv_const_apply, zero_apply, zero_sub,
      map_neg, neg_apply, sub_neg_eq_add]
    exact hω e p.2 hz u w

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
