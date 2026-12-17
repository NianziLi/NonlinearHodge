import ComplexFiberBundle.Geometry.Suspension.SuspensionConnection
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent

/-! # The descended metric on the native vertical tangent of a suspension -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

open CategoryTheory Set Filter Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SuspendedMetric

open Suspension

universe u
variable {B Y : ComplexManifold.{u}} {E Γ G : Type u}
  [TopologicalSpace E] [Group Γ] [MulAction Γ E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [Group G] [MulAction G Y.carrier] [Nonempty Y.carrier]
  [MulAction Γ Y.carrier] [ContinuousConstSMul Γ Y.carrier]
  {p : E → B.carrier} {inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e}
  (D : DeckAtlas p inv) (hp : Continuous p)
  (analytic : ∀ g : Γ, ContMDiff 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ⊤ (fun y : Y.carrier => g • y))

local notation "T" => Suspension.Total Γ E Y.carrier
local notation "π" => project (Y := Y.carrier) p inv
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IT" => 𝓘(ℂ,B.model × Y.model)
local notation "IP" => ModelWithCorners.prod IB IY
local notation "SM" => D.complexManifold (M := B) (N := Y) p inv hp analytic
local notation "tr(" i ")" => trivialization (Y := Y.carrier) p inv
    (D.chart i) hp (D.domain i).isOpen ⟨i,D.mem i⟩

/-- Complex derivative of the deck trivialization through the point. -/
def deckTangentFrame (x : (SM).carrier) :
    (B.model × Y.model) ≃L[ℂ] (B.model × Y.model) := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let b := π x
  let t := tr(b)
  have h : t.toOpenPartialHomeomorph.MDifferentiable IT IP :=
    ⟨fun z hz => (D.mdifferentiableAt_trivialization hp analytic b z hz).mdifferentiableWithinAt,
      fun z hz => (D.mdifferentiableAt_trivialization_symm hp analytic b z hz).mdifferentiableWithinAt⟩
  exact h.mfderiv (t.mem_source.mpr (D.mem b))

/-- Native vertical tangent at a point of the suspension. -/
abbrev NativeVertical (x : (SM).carrier) : Type u :=
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  TangentSequence.Vertical (E := B.model × Y.model) (B := B.model) π x

private theorem deckTangentFrame_fst (x : T) (v : B.model × Y.model) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    (deckTangentFrame D hp analytic x v).1 =
      TangentSequence.projection (E := B.model × Y.model) (B := B.model) π x v := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let b := π x
  let t := tr(b)
  have hx : x ∈ t.source := t.mem_source.mpr (D.mem b)
  have germ : (Prod.fst ∘ t : T → B.carrier) =ᶠ[𝓝 x] π := t.coe_fst_eventuallyEq_proj hx
  have h : mfderiv IT IB (Prod.fst ∘ t) x = mfderiv IT IB π x := germ.mfderiv_eq
  have ht := D.mdifferentiableAt_trivialization hp analytic b x hx
  rw [mfderiv_comp x mdifferentiableAt_fst ht,mfderiv_fst] at h
  exact congrArg (fun L : (B.model × Y.model) →L[ℂ] B.model => L v) h

/-- The relative tangent is identified with the fiber tangent by the
derivative of the actual deck chart. -/
def deckVerticalFrame (x : (SM).carrier) :
    NativeVertical D hp analytic x ≃ₗ[ℂ] Y.model := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let d := deckTangentFrame D hp analytic x
  let lift (v : Y.model) : NativeVertical D hp analytic x :=
    ⟨d.symm (0,v),by
      change TangentSequence.projection (E := B.model × Y.model) (B := B.model) π x
        (d.symm (0,v)) = 0
      exact (deckTangentFrame_fst D hp analytic x (d.symm (0,v))).symm.trans
        (congrArg Prod.fst (d.apply_symm_apply (0,v)))⟩
  refine
    { toFun := fun v => (d v.val).2
      map_add' := ?_
      map_smul' := ?_
      invFun := lift
      left_inv := ?_
      right_inv := ?_ }
  · intro v w
    exact congrArg Prod.snd (d.map_add v.val w.val)
  · intro c v
    exact congrArg Prod.snd (d.map_smul c v.val)
  · intro v
    apply Subtype.ext
    change d.symm (0,(d v.val).2) = v.val
    have first : (d v.val).1 = 0 := (deckTangentFrame_fst D hp analytic x _).trans v.property
    have e : (0,(d v.val).2) = d v.val := Prod.ext first.symm rfl
    exact (congrArg d.symm e).trans (d.symm_apply_apply v.val)
  · intro v
    exact congrArg Prod.snd (d.apply_symm_apply (0,v))

private theorem chart_representative (e : E) (y : Y.carrier) :
    (tr(p e)) (quotientMap (e,y)) = (p e, (D.sheet (p e) e)⁻¹ • y) := by
  let b := p e
  let O := D.domain b
  let z : RestrictedSource p O Y.carrier := ⟨(e,y),D.mem b⟩
  let q := restrictedQuotient p inv z
  change (tr(b)) q.val = _
  rw [trivialization_apply_product]
  have coord := toProduct_onRep p inv (D.chart b) hp O.isOpen z
  rw [coord]
  change _ = (p e, (D.sheet b e)⁻¹ • y)
  rw [D.sheet_on b e (D.mem b)]
  exact Prod.ext ((D.chart b).base ⟨e,D.mem b⟩) rfl

include analytic in
/-- Varying the fiber coordinate with a fixed lift of the base defines a
holomorphic map into the suspension. -/
theorem fiberInsertion_holomorphic (e : E) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    MDifferentiable IY IT (fun y : Y.carrier => (quotientMap (e,y) : T)) := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let b := p e
  let t := tr(b)
  let a := D.sheet b e
  let k (y : Y.carrier) := (b,a⁻¹ • y)
  have law (y : Y.carrier) : t (quotientMap (e,y)) = k y :=
    chart_representative D hp e y
  have eq : (fun y : Y.carrier => (quotientMap (e,y) : T)) = t.toOpenPartialHomeomorph.symm ∘ k := by
    funext y
    change quotientMap (e,y) = t.toOpenPartialHomeomorph.symm (k y)
    have hy : (quotientMap (e,y) : T) ∈ t.source := t.mem_source.mpr (D.mem b)
    exact (t.toOpenPartialHomeomorph.left_inv hy).symm.trans
      (congrArg t.toOpenPartialHomeomorph.symm (law y))
  rw [eq]
  intro y
  have hk : MDifferentiableAt IY IP k y :=
    mdifferentiableAt_const.prodMk ((analytic a⁻¹).mdifferentiable (by simp) y)
  exact (D.mdifferentiableAt_trivialization_symm hp analytic b (k y)
    (t.mem_target.mpr (D.mem b))).comp y hk

/-- Differentiating the actual fiber insertion gives a native vertical vector. -/
def insertVertical (e : E) (y : Y.carrier) (v : Y.model) :
    NativeVertical D hp analytic (quotientMap (e,y)) := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let a : T := quotientMap (e,y)
  let j (z : Y.carrier) : T := quotientMap (e,z)
  have hd : MDifferentiableAt IY IT j y := fiberInsertion_holomorphic D hp analytic e y
  have hp' : MDifferentiableAt IT IB π (j y) :=
    (D.holomorphicProjection (M := B) (N := Y) p inv hp analytic).holomorphic a
  refine ⟨mfderiv IY IT j y v,?_⟩
  change mfderiv IT IB π (j y) (mfderiv IY IT j y v) = 0
  rw [← mfderiv_comp_apply y hp' hd v,
    show π ∘ j = (fun _ => p e) from rfl,mfderiv_const]
  rfl

private theorem frame_insertVertical (e : E) (y : Y.carrier) (v : Y.model) :
    deckVerticalFrame D hp analytic _ (insertVertical D hp analytic e y v) =
      jac Y (fun z : Y.carrier => (D.sheet (p e) e)⁻¹ • z) y v := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let a : T := quotientMap (e,y)
  let j (z : Y.carrier) : T := quotientMap (e,z)
  let b := p e
  let t := tr(b)
  have hx : a ∈ t.source := t.mem_source.mpr (D.mem b)
  let k (z : Y.carrier) := (b,(D.sheet (p e) e)⁻¹ • z)
  have eq : t ∘ j = k := funext (chart_representative D hp e)
  have ht : MDifferentiableAt IT IP t (j y) := D.mdifferentiableAt_trivialization hp analytic b a hx
  have hd : MDifferentiableAt IY IT j y := fiberInsertion_holomorphic D hp analytic e y
  change (mfderiv IT IP t (j y) (mfderiv IY IT j y v)).2 = _
  rw [← mfderiv_comp_apply y ht hd v,eq]
  have ha : MDifferentiableAt IY IY (fun z : Y.carrier => (D.sheet (p e) e)⁻¹ • z) y :=
    (analytic _).mdifferentiable (by simp) y
  have db : MDifferentiableAt IY IB (fun _ : Y.carrier => b) y := mdifferentiableAt_const
  have h := db.mfderiv_prod ha
  rw [show mfderiv IY IP k y = _ from h]
  rfl

variable (ρ : Γ →* G)
  (hol : ∀ g : G, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun y : Y.carrier => g • y))
  (metric : Tensor Y)
local notation "K" => @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) metric

/-- The family obtained from the harmonic coset map, evaluated on two
vectors of the native vertical kernel of the suspension. -/
def nativeFiberMetric (A : E → G ⧸ K) (x : (SM).carrier) (v w : NativeVertical D hp analytic x) : ℂ :=
  let b := π x
  let y := ((tr(b)) x).2
  let F := deckVerticalFrame D hp analytic x
  (family Y hol metric A (D.unitPoint b b (D.mem b))).eval (y,F v,F w)

/-- In the centered deck chart the fiber-coordinate metric transforms by
the actual tangent map of the deck transformation. -/
private theorem metricInDeckFrame (H : E → G ⧸ K) (hact : ∀ (a : Γ), (fun y : Y.carrier => a • y) =
    (fun y : Y.carrier => ρ a • y)) (equiv : ∀ (a : Γ) (x : E), H (a • x) = ρ a • H x)
    (e : E) (y : Y.carrier) (v w : Y.model) :
    let b := p e
    let g := D.sheet b e
    let e₀ := D.unitPoint b b (D.mem b)
    (family Y hol metric H e₀).eval
      (((tr(b)) (quotientMap (Γ := Γ) (e,y))).2,
        jac Y (fun z : Y.carrier => g⁻¹ • z) y v,
        jac Y (fun z : Y.carrier => g⁻¹ • z) y w) =
      (family Y hol metric H e).eval (y,v,w) := by
  intro b g e₀
  have he : g • e₀ = e := D.sheet_smul_unitPoint b e (D.mem b)
  have hy := congrArg Prod.snd (chart_representative D hp e y)
  change ((tr(b)) (quotientMap (Γ := Γ) (e,y))).2 = g⁻¹ • y at hy
  have eq : g⁻¹ • e = e₀ := (congrArg (g⁻¹ • ·) he).symm.trans (inv_smul_smul _ _)
  have h := evaluation_invariant Y hol ρ metric H equiv g⁻¹ e (y,v,w)
  rw [eq] at h
  have hact' : (g⁻¹ • y : Y.carrier) = ρ g⁻¹ • y := congrFun (hact g⁻¹) y
  rw [hy,hact',hact g⁻¹]
  exact h

/-- Evaluating on the differentials of the fiber insertion gives the
prescribed metric in every lifted fiber. -/
theorem nativeFiberMetric_on_representative (H : E → G ⧸ K)
    (hact : ∀ (a : Γ), (fun y : Y.carrier => a • y) = (fun y : Y.carrier => ρ a • y))
    (equiv : ∀ (a : Γ) (x : E), H (a • x) = ρ a • H x)
    (e : E) (y : Y.carrier) (v w : Y.model) :
    let x : T := quotientMap (Γ := Γ) (e,y)
    nativeFiberMetric D hp analytic hol metric H x
      (insertVertical D hp analytic e y v) (insertVertical D hp analytic e y w) =
        (family Y hol metric H e).eval (y,v,w) := by
  intro x
  change (family Y hol metric H (D.unitPoint (p e) (p e) (D.mem (p e)))).eval
      (((tr(p e)) x).2,
        deckVerticalFrame D hp analytic x (insertVertical D hp analytic e y v),
        deckVerticalFrame D hp analytic x (insertVertical D hp analytic e y w)) = _
  rw [frame_insertVertical D hp analytic,frame_insertVertical D hp analytic]
  exact metricInDeckFrame D hp ρ hol metric H hact equiv e y v w


/-- Positivity of the descended Hermitian metric holds on the actual
relative tangent of the suspension. -/
theorem nativeFiberMetric_positive (H : E → G ⧸ K) (good : PositiveHermitian Y metric)
    (x : (SM).carrier) (v : NativeVertical D hp analytic x) (hv : v ≠ 0) :
    0 < (nativeFiberMetric D hp analytic hol metric H x v v).re := by
  let b := π x
  let F := deckVerticalFrame D hp analytic x
  have hn : F v ≠ 0 := fun e => hv (F.injective (e.trans F.map_zero.symm))
  exact (family_positive Y hol metric H (D.unitPoint b b (D.mem b)) good).positive
    ((tr(b)) x).2 (F v) hn


/-- The pullback of the native metric to each parametrized fiber is
Kähler. The underlying fiberwise identification uses the differential
of the actual insertion into the suspension. -/
theorem nativeFiberMetric_fiber_kahler
    (H : E → G ⧸ K)
    (hact : ∀ (a : Γ), (fun y : Y.carrier => a • y) = (fun y : Y.carrier => ρ a • y))
    (equiv : ∀ (a : Γ) (x : E), H (a • x) = ρ a • H x)
    (good : Kahler Y metric) (e : E) :
    Kahler Y ⟨fun t => nativeFiberMetric D hp analytic hol metric H _
      (insertVertical D hp analytic e t.1 t.2.1) (insertVertical D hp analytic e t.1 t.2.2)⟩ := by
  have eq : (⟨fun t => nativeFiberMetric D hp analytic hol metric H _
      (insertVertical D hp analytic e t.1 t.2.1) (insertVertical D hp analytic e t.1 t.2.2)⟩ :
        Tensor Y) = family Y hol metric H e := by
    congr 1
    funext t
    exact nativeFiberMetric_on_representative D hp analytic ρ hol metric H hact equiv e t.1 t.2.1 t.2.2
  rw [eq]
  letI := pullAction Y hol
  obtain ⟨a,ha⟩ := MulAction.ofQuotientStabilizer_mem_orbit G metric (H e)
  change Kahler Y (MulAction.ofQuotientStabilizer G metric (H e))
  rw [← ha]
  exact kahler_pull Y hol a metric good


/-- A frame lifting the coset of the harmonic reduction gives unitary
fiber coordinates. The two arguments are pushed forward by the actual
differential of the frame action and then by the fiber insertion. -/
theorem nativeFiberMetric_in_reductionFrame
    (H : E → G ⧸ K)
    (hact : ∀ a : Γ, (fun y : Y.carrier => a • y) = (fun y : Y.carrier => ρ a • y))
    (equiv : ∀ (a : Γ) (x : E), H (a • x) = ρ a • H x)
    (e : E) (g : G) (hg : QuotientGroup.mk g = H e)
    (y : Y.carrier) (v w : Y.model) :
    let u := tangentPair Y g (y,v,w)
    nativeFiberMetric D hp analytic hol metric H _
      (insertVertical D hp analytic e u.1 u.2.1)
      (insertVertical D hp analytic e u.1 u.2.2) = metric.eval (y,v,w) := by
  intro u
  rw [nativeFiberMetric_on_representative D hp analytic ρ hol metric H hact equiv]
  letI := pullAction Y hol
  have eq : family Y hol metric H e = g • metric := by
    change MulAction.ofQuotientStabilizer G metric (H e) = g • metric
    rw [← hg,MulAction.ofQuotientStabilizer_mk]
  rw [eq]
  change metric.eval (tangentPair Y g⁻¹ (tangentPair Y g (y,v,w))) = _
  rw [← tangentPair_mul Y hol,inv_mul_cancel,tangentPair_one]

section Smooth

variable {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
local instance fiberRealNormedSpace : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model

/-- In a smoothly varying reduction frame the coefficients of the native
vertical metric are jointly smooth in the base and fiber chart variables.
The proof computes the pullback in that frame; the geometric availability
of smooth local reduction frames is independent of this calculation. -/
theorem nativeFiberMetric_smooth_in_reductionFrames
    (H : E → G ⧸ K)
    (hact : ∀ a : Γ, (fun y : Y.carrier => a • y) = (fun y : Y.carrier => ρ a • y))
    (equiv : ∀ (a : Γ) (x : E), H (a • x) = ρ a • H x)
    (good : Kahler Y metric) (e : S₀ → E) (g : S₀ → G)
    (lift : ∀ s, QuotientGroup.mk (g s) = H (e s))
    {O : Set Y.model} (hO : IsOpen O) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn IY IY φ O) (v w : Y.model) :
    ContDiffOn ℝ ∞ (fun z : S₀ × Y.model =>
      let s := z.1
      let t := z.2
      let a := tangentPair Y (g s) (φ t, mfderiv IY IY φ t v, mfderiv IY IY φ t w)
      nativeFiberMetric D hp analytic hol metric H _
        (insertVertical D hp analytic (e s) a.1 a.2.1)
        (insertVertical D hp analytic (e s) a.1 a.2.2)) (Set.univ ×ˢ O) := by
  have hs : ContDiffOn ℝ ∞ (fun z : S₀ × Y.model => coefficient Y metric φ v w z.2)
      (Set.univ ×ˢ O) :=
    (good.smooth hO φ hφ v w).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply hs.congr
  intro z _
  exact nativeFiberMetric_in_reductionFrame D hp analytic ρ hol metric H hact equiv
    (e z.1) (g z.1) (lift z.1) (φ z.2) (mfderiv IY IY φ z.2 v) (mfderiv IY IY φ z.2 w)

end Smooth

section ReductionCharts

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G Y.carrier]

/-- A continuous gauge acts by a homeomorphism on the actual local
suspension product. Charts for a harmonic reduction use the inverse of the
gauge on the fiber, fixing the base point. -/
def reductionFrameChart (b : B.carrier) (g : D.domain b → G) (hg : Continuous g) :
    (π ⁻¹' (D.domain b : Set B.carrier)) ≃ₜ D.domain b × Y.carrier := by
  let H : D.domain b × Y.carrier ≃ₜ D.domain b × Y.carrier :=
    { toFun := fun z => (z.1,(g z.1)⁻¹ • z.2)
      invFun := fun z => (z.1,g z.1 • z.2)
      left_inv := fun z => Prod.ext rfl (smul_inv_smul (g z.1) z.2)
      right_inv := fun z => Prod.ext rfl (inv_smul_smul (g z.1) z.2)
      continuous_toFun := continuous_fst.prodMk ((hg.comp continuous_fst).inv.smul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((hg.comp continuous_fst).smul continuous_snd) }
  exact (productHomeomorph (Y := Y.carrier) p inv (D.chart b) hp (D.domain b).isOpen).trans H

omit [Nonempty Y.carrier] in
/-- The inverse actual chart sends the fiber coordinate into the
suspension using the gauge and the local section of the deck cover. -/
theorem reductionFrameChart_symm_rep
    (b : B.carrier) (g : D.domain b → G) (hg : Continuous g) (s : D.domain b) (y : Y.carrier) :
    ((reductionFrameChart D hp b g hg).symm (s,y)).val =
      (quotientMap (Γ := Γ) (D.unitPoint b s.val s.property,g s • y) : T) := rfl

include hol in
/-- The tangent of the inverse actual reduction chart in the fiber
direction is the pushforward used in the unitary metric formula. -/
theorem reductionFrameChart_symm_vertical
    (b : B.carrier) (g : D.domain b → G) (hg : Continuous g) (s : D.domain b)
    (y : Y.carrier) (v : Y.model) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    let e := D.unitPoint b s.val s.property
    mfderiv IY IT (fun z => ((reductionFrameChart D hp b g hg).symm (s,z)).val) y v =
      (insertVertical D hp analytic e (g s • y)
        (jac Y (fun z : Y.carrier => g s • z) y v)).val := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let e := D.unitPoint b s.val s.property
  let j := fun w : Y.carrier => (quotientMap (Γ := Γ) (e,w) : T)
  let a := fun w : Y.carrier => g s • w
  change mfderiv IY IT (j ∘ a) y v = mfderiv IY IT j (a y) (mfderiv IY IY a y v)
  have hj : MDifferentiableAt IY IT j (a y) := fiberInsertion_holomorphic D hp analytic e (a y)
  have ha : MDifferentiableAt IY IY a y := hol (g s) y
  exact mfderiv_comp_apply y hj ha v

end ReductionCharts

end NonlinearHodge.PaperGeometry.SuspendedMetric
