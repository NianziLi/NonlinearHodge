import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFields
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-! # Infinitesimal actions in holomorphic coordinates

The action is written near the identity in a complex Lie group chart.
The bracket convention is the one from right-invariant fields, which is
the convention for a left action. Vertical coefficients may vary over
the base, since vertical differentiation never differentiates them there.
-/

noncomputable section
open Set Filter VectorField
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

variable {E L V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Differentiation in the group variable at the identity of an action. -/
def fundamental (act : L × V → V) (y : V) (ξ : L) : V :=
  fderiv ℂ act (0,y) (ξ,0)

/-- Joint regularity of the action gives the required regularity for
all varying holomorphic Lie-algebra coefficients. -/
theorem fundamental_differentiableAt (act : L × V → V) (x : E) (y : V) (a : E → L)
    {W : Set (L × V)} (oW : IsOpen W) (inW : (0,y) ∈ W)
    (hact : DifferentiableOn ℂ act W) (ha : DifferentiableAt ℂ a x) :
    DifferentiableAt ℂ (fun p : E × V => fundamental act p.2 (a p.1)) (x,y) := by
  letI := FiniteDimensional.complete ℂ V
  let r : E × V → L × V := fun p => (0,p.2)
  have dr : DifferentiableAt ℂ r (x,y) := (differentiableAt_const (0 : L)).prodMk differentiableAt_snd
  have hr : ContDiffAt ℂ ⊤ act (0,y) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd oW hact).contDiffOn
      oW.uniqueDiffOn).contDiffAt (oW.mem_nhds inW)
  have d := (hr.fderiv_right (m := 1) le_top).differentiableAt_one
  exact (d.comp (x,y) dr).clm_apply
    ((ha.comp (x,y) differentiableAt_fst).prodMk (differentiableAt_const (0 : V)))

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ V] in
/-- This specialization is the infinitesimal field on a single fiber. -/
theorem fundamental_fixed_differentiableAt (act : L × V → V) (y : V) (ξ : L)
    (hact : ContDiffAt ℂ 2 act (0,y)) :
    DifferentiableAt ℂ (fun z => fundamental act z ξ) y := by
  have d := (hact.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dz : DifferentiableAt ℂ (fun z : V => ((0 : L),z)) y :=
    (differentiableAt_const (0 : L)).prodMk differentiableAt_id
  exact (d.comp y dz).clm_apply (differentiableAt_const (ξ,(0 : V)))

/-- A coordinate expression for the Lie bracket determined by right
translation in a Lie group chart. -/
def actionBracket (mul : L × L → L) (ξ η : L) : L :=
  lieBracket ℂ (fun z => fundamental mul z ξ) (fun z => fundamental mul z η) 0

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ V] in
private theorem derivative_slice (act : L × V → V) (z : V) (ξ : L)
    (hd : DifferentiableAt ℂ act (0,z)) :
    fderiv ℂ (fun g => act (g,z)) 0 ξ = fundamental act z ξ := by
  have H : HasFDerivAt (fun g : L => (g,z))
      ((ContinuousLinearMap.id ℂ L).prod (0 : L →L[ℂ] V)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : L)).prodMk (hasFDerivAt_const z 0)
  have der := hd.hasFDerivAt.comp (0 : L) H
  have h : HasFDerivAt (fun g => act (g,z)) _ 0 := der
  rw [h.fderiv]
  rfl

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ V] in
/-- The derivative of a genuine local left action respects the bracket
of its right-invariant infinitesimal generators. The only group-law
input below is the action identity as a germ, rather than a bracket law. -/
theorem fundamental_bracket (mul : L × L → L) (act : L × V → V) (y : V)
    (unit : act (0,y) = y)
    (hm : ContDiffAt ℂ 2 mul (0,0)) (hact : ContDiffAt ℂ 2 act (0,y))
    (leftId : ∀ᶠ g in 𝓝 (0 : L), mul (0,g) = g)
    (assoc : ∀ᶠ g in 𝓝 (0 : L), (fun h => act (mul (h,g),y)) =ᶠ[𝓝 (0 : L)]
      (fun h => act (h,act (g,y)))) (ξ η : L) :
    lieBracket ℂ (fun z => fundamental act z ξ) (fun z => fundamental act z η) y =
      fundamental act y (actionBracket mul ξ η) := by
  let q (g : L) := act (g,y)
  have hslice : ContDiffAt ℂ 2 (fun g : L => (g,y)) (0 : L) :=
    contDiffAt_id.prodMk contDiffAt_const
  have dq : ContDiffAt ℂ 2 q 0 := hact.comp (0 : L) hslice
  have dcont : ContinuousAt q 0 := dq.continuousAt
  have hm₀ : ∀ᶠ g in 𝓝 ((0 : L),(0 : L)), ContDiffAt ℂ 2 mul g :=
    hm.eventually (by simp)
  have ha₀ : ∀ᶠ g in 𝓝 ((0 : L),y), ContDiffAt ℂ 2 act g :=
    hact.eventually (by simp)
  have hn₁ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ mul (0,g) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hm₀).mono
      fun _ h => h.differentiableAt (by norm_num)
  have hn₂ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ (fun h : L => act (h,y)) g :=
    (dq.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have hn₃ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ act (0,q g) := by
    have d : ContinuousAt (fun g : L => ((0 : L),q g)) (0 : L) :=
      continuous_const.continuousAt.prodMk dcont
    have h : (fun g : L => ((0 : L),q g)) 0 = (0,y) := Prod.ext rfl unit
    exact (d.eventually (h.symm ▸ ha₀)).mono fun _ r => r.differentiableAt (by norm_num)
  have related (w : L) : (fun g => fderiv ℂ q g (fundamental mul g w)) =ᶠ[𝓝 0]
      (fun z => fundamental act z w) ∘ q := by
    filter_upwards [hn₁,hn₂,hn₃,leftId,assoc] with g dm da db hg he
    have hc : DifferentiableAt ℂ (fun h : L => mul (h,g)) (0 : L) :=
      dm.comp 0 (differentiableAt_id.prodMk (differentiableAt_const g))
    have hq : DifferentiableAt ℂ q (mul (0,g)) := by rw [hg]; exact da
    have ce := fderiv_comp (0 : L) hq hc
    have hh := congrArg (fun w' : L →L[ℂ] V => w' w) (he.fderiv_eq.symm.trans ce)
    change fderiv ℂ (fun h : L => act (h,q g)) 0 w =
      fderiv ℂ q (mul (0,g)) (fderiv ℂ (fun h : L => mul (h,g)) 0 w) at hh
    rw [derivative_slice act (q g) w db, hg, derivative_slice mul g w dm] at hh
    exact hh.symm
  have h1 := fundamental_fixed_differentiableAt mul 0 ξ hm
  have h2 := fundamental_fixed_differentiableAt mul 0 η hm
  have h3 : DifferentiableAt ℂ (fun z => fundamental act z ξ) (q 0) := by
    rw [show q 0 = y from unit]
    exact fundamental_fixed_differentiableAt act y ξ hact
  have h4 : DifferentiableAt ℂ (fun z => fundamental act z η) (q 0) := by
    rw [show q 0 = y from unit]
    exact fundamental_fixed_differentiableAt act y η hact
  have out := (SemisimpleEnergy.lieBracket_related 0 dq h1 h2 h3 h4 (related ξ) (related η)).symm
  rw [show q 0 = y from unit] at out
  exact out.trans (derivative_slice act y _ (hact.differentiableAt (by norm_num)))

/-- Infinitesimal fields obtained from left translation, in the same chart. -/
def leftInvariant (mul : L × L → L) (z ξ : L) : L := fderiv ℂ mul (z,0) (0,ξ)

omit [FiniteDimensional ℂ L] in
/-- The two mixed second derivatives of multiplication give opposite
brackets for the left and right translation conventions. -/
theorem actionBracket_eq_neg_left (mul : L × L → L) (hm : ContDiffAt ℂ 2 mul (0,0))
    (leftId : (fun g => mul (0,g)) =ᶠ[𝓝 0] id)
    (rightId : (fun g => mul (g,0)) =ᶠ[𝓝 0] id) (ξ η : L) :
    actionBracket mul ξ η = -lieBracket ℂ (fun z => leftInvariant mul z ξ)
      (fun z => leftInvariant mul z η) 0 := by
  have dm := hm.differentiableAt (by norm_num)
  have hR (w : L) : fundamental mul 0 w = w := by
    rw [← derivative_slice mul 0 w dm, rightId.fderiv_eq, fderiv_id]
    rfl
  have incl (z : L) : HasFDerivAt (fun t : L => (z,t))
      ((0 : L →L[ℂ] L).prod (ContinuousLinearMap.id ℂ L)) 0 :=
    (hasFDerivAt_const z 0).prodMk (hasFDerivAt_id _)
  have hL (w : L) : leftInvariant mul 0 w = w := by
    have D : HasFDerivAt (fun z => mul (0,z)) _ 0 := dm.hasFDerivAt.comp 0 (incl 0)
    have h := congrArg (fun m : L →L[ℂ] L => m w) (D.fderiv.symm.trans leftId.fderiv_eq)
    exact h.trans (by rw [fderiv_id]; rfl)
  have hh := ((hm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have dR (a b : L) : fderiv ℂ (fun z => fundamental mul z b) 0 a =
      fderiv ℂ (fderiv ℂ mul) (0,0) (0,a) (b,0) := by
    have H := (hh.comp 0 (incl 0)).clm_apply (hasFDerivAt_const (b,(0 : L)) 0)
    have h : HasFDerivAt (fun z => fundamental mul z b) _ 0 := H
    rw [h.fderiv]
    simp
  have dL (a b : L) : fderiv ℂ (fun z => leftInvariant mul z b) 0 a =
      fderiv ℂ (fderiv ℂ mul) (0,0) (a,0) (0,b) := by
    have h0 : HasFDerivAt (fun z : L => (z,(0 : L)))
        ((ContinuousLinearMap.id ℂ L).prod (0 : L →L[ℂ] L)) 0 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const 0 0)
    have base : HasFDerivAt (fun z : L => fderiv ℂ mul (z,0)) _ 0 := HasFDerivAt.comp (f := fun z : L => (z,(0 : L))) 0 hh h0
    have H := base.clm_apply (hasFDerivAt_const ((0 : L),b) 0)
    have h : HasFDerivAt (fun z => leftInvariant mul z b) _ 0 := H
    rw [h.fderiv]
    simp
  simp only [actionBracket,lieBracket_eq,hR,hL,dR,dL]
  rw [(hm.isSymmSndFDerivAt (by simp)).eq (0,ξ) (η,0),
    (hm.isSymmSndFDerivAt (by simp)).eq (0,η) (ξ,0)]
  abel

/-- The actual fiber tangent field in a local product chart over the base. -/
def verticalAction (act : L × V → V) (a : E → L) (p : E × V) : E × V :=
  (0,fundamental act p.2 (a p.1))

theorem verticalAction_holomorphic (act : L × V → V) (x : E) (y : V) (a : E → L)
    {W : Set (L × V)} (oW : IsOpen W) (inW : (0,y) ∈ W)
    (hact : DifferentiableOn ℂ act W) (ha : DifferentiableAt ℂ a x) :
    DifferentiableAt ℂ (verticalAction act a) (x,y) :=
  (differentiableAt_const (0 : E)).prodMk (fundamental_differentiableAt act x y a oW inW hact ha)

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ V] in
private theorem verticalAction_bracket_block (act : L × V → V) (x : E) (y : V) (a b : E → L)
    (ha : DifferentiableAt ℂ (verticalAction act a) (x,y))
    (hb : DifferentiableAt ℂ (verticalAction act b) (x,y)) :
    lieBracket ℂ (verticalAction act a) (verticalAction act b) (x,y) =
      (0,lieBracket ℂ (fun z => fundamental act z (a x)) (fun z => fundamental act z (b x)) y) := by
  have incl : HasFDerivAt (fun z : V => (x,z))
      ((0 : V →L[ℂ] E).prod (ContinuousLinearMap.id ℂ V)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id _)
  have block (u : E → L) (d : DifferentiableAt ℂ (verticalAction act u) (x,y)) (w : V) :
      fderiv ℂ (verticalAction act u) (x,y) (0,w) =
        (0, fderiv ℂ (fun z => fundamental act z (u x)) y w) := by
    have h := (d.hasFDerivAt.comp y incl)
    have hx : DifferentiableAt ℂ (fun z => fundamental act z (u x)) y :=
      (ContinuousLinearMap.snd ℂ E V).differentiableAt.comp y h.differentiableAt
    have hh : HasFDerivAt (fun z => (0,fundamental act z (u x)))
        ((0 : V →L[ℂ] E).prod (fderiv ℂ (fun z => fundamental act z (u x)) y)) y :=
      (hasFDerivAt_const 0 y).prodMk hx.hasFDerivAt
    have eq := congrArg (fun D : V →L[ℂ] E × V => D w) (h.fderiv.symm.trans hh.fderiv)
    exact eq
  simp only [lieBracket_eq]
  change (fderiv ℂ (verticalAction act b) (x,y) (0,fundamental act y (a x)) -
    fderiv ℂ (verticalAction act a) (x,y) (0,fundamental act y (b x))) = _
  rw [block b hb, block a ha]
  simp

/-- The independent bracket calculation needed for the associated Higgs
field: base-dependent coefficients that commute in the principal Lie
algebra give commuting vertical fields. -/
theorem verticalAction_commute (mul : L × L → L) (act : L × V → V)
    (x : E) (y : V) (a b : E → L) {W : Set (L × V)}
    (oW : IsOpen W) (mem : (0,y) ∈ W) (hact : DifferentiableOn ℂ act W)
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hm : ContDiffAt ℂ 2 mul (0,0)) (unit : act (0,y) = y)
    (leftId : (fun g => mul (0,g)) =ᶠ[𝓝 0] id)
    (rightId : (fun g => mul (g,0)) =ᶠ[𝓝 0] id)
    (assoc : ∀ᶠ g in 𝓝 (0 : L), (fun h => act (mul (h,g),y)) =ᶠ[𝓝 (0 : L)]
      (fun h => act (h,act (g,y))))
    (principal : lieBracket ℂ (fun z => leftInvariant mul z (a x))
      (fun z => leftInvariant mul z (b x)) 0 = 0) :
    lieBracket ℂ (verticalAction act a) (verticalAction act b) (x,y) = 0 := by
  letI := FiniteDimensional.complete ℂ V
  have h₂ : ContDiffAt ℂ 2 act (0,y) :=
    (((MultiComplexRegularity.differentiableOn_analyticOnNhd oW hact).contDiffOn
      oW.uniqueDiffOn).contDiffAt (oW.mem_nhds mem)).of_le le_top
  rw [verticalAction_bracket_block act x y a b
    (verticalAction_holomorphic act x y a oW mem hact ha)
    (verticalAction_holomorphic act x y b oW mem hact hb),
    fundamental_bracket mul act y unit hm h₂ leftId assoc,
    actionBracket_eq_neg_left mul hm leftId rightId, principal, neg_zero]
  simp [fundamental]
  exact map_zero (fderiv ℂ act (0,y))

end NonlinearHodge.PaperGeometry.AssociatedHiggs
