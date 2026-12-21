import NonlinearBKNMorphism.Algebra.LieTheory.OrbitTangentHolomorphy
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! # Commuting fundamental fields on the product manifold -/

noncomputable section
open Set Filter Bundle VectorField
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u

local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

theorem decode_contMDiffAt_zero (M : ComplexManifold.{u}) (x : M.carrier) :
    ContMDiffAt J(M) J(M) ⊤ (decode M x) 0 := by
  have ht : (0 : M.model) + chartAt M.model x x ∈ (chartAt M.model x).target :=
    zero_mem_centeredTarget M x
  have h : ContMDiffOn J(M) J(M) ⊤ (chartAt M.model x).symm (chartAt M.model x).target :=
    contMDiffOn_chart_symm
  have hadd : ContMDiffAt J(M) J(M) ⊤ (fun v : M.model => v + chartAt M.model x x) 0 :=
    (contDiffAt_id.add contDiffAt_const).contMDiffAt
  exact (h _ ht).contMDiffAt ((chartAt M.model x).open_target.mem_nhds ht) |>.comp 0 hadd

private theorem decode_mfderiv_inverse (M : ComplexManifold.{u}) (x : M.carrier) :
    ∀ᶠ z in 𝓝 (0 : M.model), (mfderiv J(M) J(M) (decode M x) z).IsInvertible ∧
      (mfderiv J(M) J(M) (decode M x) z).inverse =
        mfderiv J(M) J(M) (encode M x) (decode M x z) := by
  filter_upwards [(centeredTarget_open M x).mem_nhds (zero_mem_centeredTarget M x)] with z hz
  let y := decode M x z
  have hy : y ∈ (chartAt M.model x).source := (chartAt M.model x).map_target hz
  have hd := decode_hol M hz
  have he := encode_hol M hy
  have e : encode M x y = z := encode_decode M hz
  have h₁ : (encode M x) ∘ (decode M x) =ᶠ[𝓝 z] id := by
    filter_upwards [(centeredTarget_open M x).mem_nhds hz] with v hv
    exact encode_decode M hv
  have h₂ : (decode M x) ∘ (encode M x) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartAt M.model x).open_source.mem_nhds hy] with v hv
    exact decode_encode M hv
  have l := h₁.mfderiv_eq (I := J(M)) (I' := J(M))
  rw [mfderiv_comp z he hd,mfderiv_id] at l
  have r := h₂.mfderiv_eq (I := J(M)) (I' := J(M))
  have hd' : MDifferentiableAt J(M) J(M) (decode M x) (encode M x y) := by
    rwa [e]
  rw [mfderiv_comp y hd' he, e, mfderiv_id] at r
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse r l,ContinuousLinearMap.inverse_eq r l⟩

section GroupBracket

variable {G : ComplexManifold.{u}} [Group G.carrier] [LieGroup J(G) ⊤ G.carrier]

private theorem pullback_leftInvariant (ξ : GroupLieAlgebra J(G) G.carrier) :
    mpullback J(G) J(G) (decode G 1) (mulInvariantVectorField ξ) =ᶠ[𝓝 (0 : G.model)]
      fun z => leftInvariant (localMul G) z ξ := by
  have hm : MDifferentiable (J(G).prod J(G)) J(G) (fun p : G.carrier × G.carrier => p.1 * p.2) :=
    (contMDiff_mul J(G) ⊤).mdifferentiable (by simp)
  let d := decode G 1
  have hd := (decode_hol G (zero_mem_centeredTarget G (1 : G.carrier))).continuousAt
  have hs : d 0 ∈ (chartAt G.model (1 : G.carrier)).source := by
    rw [show d 0 = 1 from decode_zero G 1]
    exact mem_chart_source _ _
  obtain ⟨U,hU,oU,h0⟩ := mem_nhds_iff.mp (localMul_eventually_differentiable G hm)
  have hh : ContinuousAt (fun z : G.model => (z,(0 : G.model))) 0 :=
    continuous_id.continuousAt.prodMk continuous_const.continuousAt
  filter_upwards [decode_mfderiv_inverse G 1,hd ((chartAt G.model _).open_source.mem_nhds hs),
    hh (oU.mem_nhds h0)] with z hz hs' hu
  let k (g : G.carrier) := d z * g
  have dk : MDifferentiableAt J(G) J(G) k 1 :=
    (hm (d z,1)).comp 1 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have enc : MDifferentiableAt J(G) J(G) (encode G 1) (k 1) := by
    simpa [k] using encode_hol G hs'
  have H := enc.hasMFDerivAt.comp (1 : G.carrier) dk.hasMFDerivAt
  have H' : HasMFDerivAt J(G) J(G) (encode G 1 ∘ k) (d 0)
      ((mfderiv J(G) J(G) (encode G 1) (k 1)).comp (mfderiv J(G) J(G) k 1)) := by
    rw [show d 0 = 1 from decode_zero G 1]
    exact H
  have h : HasFDerivAt (fun t => localMul G (z,t))
      ((mfderiv J(G) J(G) (encode G 1) (d z)).comp (mfderiv J(G) J(G) k 1)) (0 : G.model) := by
    have h' := hasMFDerivAt_iff_hasFDerivAt.mp (H'.comp 0 (decode_derivative_zero G 1))
    change HasFDerivAt (fun t => localMul G (z,t))
      (((mfderiv J(G) J(G) (encode G 1) (d z * 1)).comp (mfderiv J(G) J(G) k 1)).comp
        (ContinuousLinearMap.id ℂ G.model)) (0 : G.model) at h'
    rw [mul_one] at h'
    exact h'
  have inc : HasFDerivAt (fun t : G.model => (z,t))
      ((0 : G.model →L[ℂ] G.model).prod (ContinuousLinearMap.id ℂ G.model)) 0 :=
    (hasFDerivAt_const z 0).prodMk (hasFDerivAt_id 0)
  have hslice := HasFDerivAt.comp (f := fun t : G.model => (z,t)) 0 (hU hu).hasFDerivAt inc
  have eq := congrArg (fun L : G.model →L[ℂ] G.model => L ξ) (hslice.unique h)
  exact (show mpullback J(G) J(G) (decode G 1) (mulInvariantVectorField ξ) z =
    leftInvariant (localMul G) z ξ by
    rw [mpullback_apply, hz.2, mulInvariantVectorField]
    exact eq.symm)

/-- The coordinate multiplication formula computes mathlib's intrinsic
Lie bracket on the tangent space at the identity. -/
theorem leftBracket_eq_groupLieAlgebra (ξ η : GroupLieAlgebra J(G) G.carrier) :
    leftBracket G ξ η = (⁅ξ,η⁆ : GroupLieAlgebra J(G) G.carrier) := by
  have hξ := mdifferentiableAt_mulInvariantVectorField (g := (decode G 1 0)) ξ
  have hη := mdifferentiableAt_mulInvariantVectorField (g := (decode G 1 0)) η
  have h := mpullback_mlieBracket hξ hη (decode_contMDiffAt_zero G 1) le_top
  have h' := (pullback_leftInvariant ξ).mlieBracket_vectorField_eq (pullback_leftInvariant η)
  have modelBracket (V W : G.model → G.model) : mlieBracket J(G) V W = lieBracket ℂ V W := by
    erw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rw [h',modelBracket] at h
  have d : mfderiv J(G) J(G) (decode G 1) 0 = ContinuousLinearMap.id ℂ G.model :=
    (decode_derivative_zero G 1).mfderiv
  rw [mpullback_apply,d] at h
  let w : G.model := mlieBracket J(G) (mulInvariantVectorField ξ) (mulInvariantVectorField η) (decode G 1 0)
  have h'' : (ContinuousLinearMap.id ℂ G.model).inverse w = leftBracket G ξ η := h
  rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply] at h''
  change leftBracket G ξ η = _
  rw [GroupLieAlgebra.bracket_def, ← h'']
  exact congrArg (mlieBracket J(G) (mulInvariantVectorField ξ) (mulInvariantVectorField η)) (decode_zero G 1)

end GroupBracket

variable {S G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]
local notation "IProd" => ModelWithCorners.prod J(S) J(Y)
local notation "IGroupAction" => ModelWithCorners.prod J(G) J(Y)
local notation "IGroupMul" => ModelWithCorners.prod J(G) J(G)
local notation "IE" => 𝓘(ℂ,S.model × Y.model)

/-- The vertical vector field on the genuine product manifold induced by a
Lie-algebra-valued function on the base. -/
def orbitVertical (a : S.carrier → G.model) (p : S.carrier × Y.carrier) :
    TangentSpace IProd p :=
  (0, mfderiv J(G) J(Y) (fun g : G.carrier => g • p.2) 1 (a p.1))

theorem orbitVertical_holomorphicAt
    (actHol : ContMDiff IGroupAction J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (a : S.carrier → G.model) (p : S.carrier × Y.carrier)
    (ha : MDifferentiableAt J(S) J(G) a p.1) :
    MDifferentiableAt IProd (ModelWithCorners.tangent IProd)
      (fun q => (⟨q,orbitVertical a q⟩ : TangentBundle IProd _)) p := by
  let zeroAt := fun q : S.carrier × Y.carrier =>
    (⟨q.1,0⟩ : TangentBundle J(S) S.carrier)
  let orbitAt := fun q : S.carrier × Y.carrier => (⟨q.2,
    mfderiv J(G) J(Y) (fun g : G.carrier => g • q.2) 1 (a q.1)⟩ :
      TangentBundle J(Y) Y.carrier)
  have hz : MDifferentiableAt IProd J(S).tangent zeroAt p :=
    ((Bundle.contMDiff_zeroSection (n := 1) ℂ (TangentSpace J(S) : S.carrier → Type u)).mdifferentiableAt
      one_ne_zero).comp p mdifferentiableAt_fst
  have h := hz.prodMk (orbit_section_holomorphic actHol a p ha)
  exact ((contMDiff_equivTangentBundleProd_symm (n := 1)).mdifferentiableAt one_ne_zero).comp p h

/-- The actual manifold Lie bracket of the induced fields vanishes when
the two principal coefficients commute. -/
theorem orbitVertical_commute
    (mulHol : MDifferentiable IGroupMul J(G) (fun p : G.carrier × G.carrier => p.1 * p.2))
    (actHol : ContMDiff IGroupAction J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (a b : S.carrier → G.model) (s : S.carrier) (y : Y.carrier)
    (ha : MDifferentiableAt J(S) J(G) a s) (hb : MDifferentiableAt J(S) J(G) b s)
    (hzero : leftBracket G (a s) (b s) = 0) :
    mlieBracket IProd (orbitVertical a) (orbitVertical b) (s,y) = 0 := by
  let C (v : S.model × Y.model) := (decode S s v.1, decode Y y v.2)
  have c0 : C 0 = (s,y) := by simp [C]
  have hc : ContMDiffAt IE IProd ⊤ C 0 :=
    ((decode_contMDiffAt_zero S s).comp 0 (ContinuousLinearMap.fst ℂ S.model Y.model).contDiff.contDiffAt.contMDiffAt).prodMk
      ((decode_contMDiffAt_zero Y y).comp 0 (ContinuousLinearMap.snd ℂ S.model Y.model).contDiff.contDiffAt.contMDiffAt)
  have diffC (v : S.model × Y.model) (hv : v.1 ∈ centeredTarget S s) (hw : v.2 ∈ centeredTarget Y y) :
      mfderiv IE IProd C v =
        (mfderiv J(S) J(S) (decode S s) v.1).prodMap (mfderiv J(Y) J(Y) (decode Y y) v.2) := by
    have f := (ContinuousLinearMap.fst ℂ S.model Y.model).differentiableAt.mdifferentiableAt (x := v)
    have g := (ContinuousLinearMap.snd ℂ S.model Y.model).differentiableAt.mdifferentiableAt (x := v)
    have hfd := decode_hol S hv
    have hgd := decode_hol Y hw
    change mfderiv IE IProd (fun w => ((decode S s ∘ Prod.fst) w, (decode Y y ∘ Prod.snd) w)) v = _
    rw [(hfd.comp v f).mfderiv_prod (hgd.comp v g), mfderiv_comp v hfd f, mfderiv_comp v hgd g]
    change ((mfderiv J(S) J(S) (decode S s) v.1).comp
        (mfderiv IE J(S) (ContinuousLinearMap.fst ℂ S.model Y.model) v)).prod
      ((mfderiv J(Y) J(Y) (decode Y y) v.2).comp
        (mfderiv IE J(Y) (ContinuousLinearMap.snd ℂ S.model Y.model) v)) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have dC0 : mfderiv IE IProd C 0 = ContinuousLinearMap.id ℂ (S.model × Y.model) := by
    rw [diffC 0 (zero_mem_centeredTarget S s) (zero_mem_centeredTarget Y y)]
    change (mfderiv J(S) J(S) (decode S s) 0).prodMap (mfderiv J(Y) J(Y) (decode Y y) 0) = _
    rw [(decode_derivative_zero S s).mfderiv,(decode_derivative_zero Y y).mfderiv]
    rfl
  have actDiff := actHol.mdifferentiable (by simp)
  have germ (c : S.carrier → G.model) :
      mpullback IE IProd C (orbitVertical c) =ᶠ[𝓝 (0 : S.model × Y.model)]
        verticalAction (localAction G Y y) (c ∘ decode S s) := by
    have fstAt : ContinuousAt (Prod.fst : S.model × Y.model → S.model) 0 := continuous_fst.continuousAt
    have sndAt : ContinuousAt (Prod.snd : S.model × Y.model → Y.model) 0 := continuous_snd.continuousAt
    have hS := (centeredTarget_open S s).mem_nhds (zero_mem_centeredTarget S s)
    have hY := (centeredTarget_open Y y).mem_nhds (zero_mem_centeredTarget Y y)
    filter_upwards [fstAt hS,sndAt hY,fstAt (decode_mfderiv_inverse S s),
      sndAt (decode_mfderiv_inverse Y y),sndAt (localAction_fundamental_chart G Y actDiff y)]
      with v hv hw li ri ha'
    let f := mfderiv J(S) J(S) (decode S s) v.1
    let g := mfderiv J(Y) J(Y) (decode Y y) v.2
    obtain ⟨F,hF⟩ := li.1
    obtain ⟨H,hH⟩ := ri.1
    rw [mpullback_apply, diffC v hv hw]
    change (f.prodMap g).inverse (orbitVertical c (C v)) = _
    change ↑F = f at hF
    change ↑H = g at hH
    rw [← hF, ← hH]
    change (ContinuousLinearEquiv.toContinuousLinearMap (F.prodCongr H)).inverse _ = _
    rw [ContinuousLinearMap.inverse_equiv]
    change (F.symm 0,H.symm _) = (0, fundamental (localAction G Y y) v.2 (c (decode S s v.1)))
    rw [map_zero, ha']
    change (0,H.symm _) = (0, (mfderiv J(Y) J(Y) (encode Y y) (decode Y y v.2)) _)
    have hr := ri.2
    change g.inverse = _ at hr
    rw [← hr, ← hH, ContinuousLinearMap.inverse_equiv]
    rfl
  have A := orbitVertical_holomorphicAt actHol a (s,y) ha
  have B := orbitVertical_holomorphicAt actHol b (s,y) hb
  rw [← c0] at A B
  have h := mpullback_mlieBracket A B hc le_top
  have h' := (germ a).mlieBracket_vectorField_eq (germ b)
  have z := localAction_verticalCommute G Y mulHol actDiff (0 : S.model) y
    (a ∘ decode S s) (b ∘ decode S s)
    (mdifferentiableAt_iff_differentiableAt.mp
      ((show MDifferentiableAt J(S) J(G) a (decode S s 0) by simpa using ha).comp 0
        (decode_derivative_zero S s).mdifferentiableAt))
    (mdifferentiableAt_iff_differentiableAt.mp
      ((show MDifferentiableAt J(S) J(G) b (decode S s 0) by simpa using hb).comp 0
        (decode_derivative_zero S s).mdifferentiableAt))
    (by simpa using hzero)
  have modelBracket (V W : (S.model × Y.model) → S.model × Y.model) :
      mlieBracket IE V W = lieBracket ℂ V W := by
    erw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  simp only [modelBracket] at h h'
  have zz : lieBracket ℂ (verticalAction (localAction G Y y) (a ∘ decode S s))
      (verticalAction (localAction G Y y) (b ∘ decode S s)) 0 = 0 := z
  rw [h', zz] at h
  rw [mpullback_apply,dC0] at h
  let w : S.model × Y.model := mlieBracket IProd (orbitVertical a) (orbitVertical b) (C 0)
  have hw : (ContinuousLinearMap.id ℂ (S.model × Y.model)).inverse w = 0 := h
  rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply] at hw
  exact c0 ▸ (show mlieBracket IProd (orbitVertical a) (orbitVertical b) (C 0) = 0 from hw)

end NonlinearHodge.PaperGeometry.AssociatedHiggs
