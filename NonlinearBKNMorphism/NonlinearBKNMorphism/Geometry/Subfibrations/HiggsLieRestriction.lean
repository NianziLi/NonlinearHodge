import NonlinearBKNMorphism.Geometry.Subfibrations.ConnectionRestriction

/-!
# Lie algebra compatibility for a holomorphic reduction

Apply the bracket theorem for fundamental fields of the first article to
left multiplication on the ambient group, first via the subgroup and
then via the ambient group itself. Evaluation at 1 recovers the actual
complex Lie differential.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.AssociatedHiggs

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

local instance restrictionBracket (T : ComplexManifold.{u}) [Group T.carrier] :
    Bracket T.model T.model := groupTangentBracket T

section Action

variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)

theorem orbit_bracket
    (hm : MDifferentiable (ModelWithCorners.prod IG IG) IG
      (fun p : G.carrier × G.carrier => p.1 * p.2))
    (ha : HolomorphicAction G Y) (y : Y.carrier) (v w : G.model) :
    VectorField.lieBracket ℂ (fun z => fundamental (localAction G Y y) z v)
        (fun z => fundamental (localAction G Y y) z w) 0 =
      -(show Y.model from mfderiv IG IY (fun g : G.carrier => g • y) 1 (⁅v,w⁆ : G.model)) := by
  let _ := FiniteDimensional.completeSpace ℂ G.model
  obtain ⟨U,hu,ou,hu₀⟩ := mem_nhds_iff.mp (localMul_eventually_differentiable G hm)
  obtain ⟨W,hw,ow,hw₀⟩ := mem_nhds_iff.mp (localAction_eventually_differentiable G Y ha y)
  have sm : ContDiffAt ℂ 2 (localMul G) (0,0) :=
    (((MultiComplexRegularity.differentiableOn_analyticOnNhd ou
      (fun p hp => (hu hp).differentiableWithinAt)).contDiffOn ou.uniqueDiffOn).contDiffAt
      (ou.mem_nhds hu₀)).of_le le_top
  have sa : ContDiffAt ℂ 2 (localAction G Y y) (0,0) :=
    (((MultiComplexRegularity.differentiableOn_analyticOnNhd ow
      (fun p hp => (hw hp).differentiableWithinAt)).contDiffOn ow.uniqueDiffOn).contDiffAt
      (ow.mem_nhds hw₀)).of_le le_top
  have ho : localAction G Y y (0,0) = 0 := by simp [localAction]
  have h₁ := fundamental_bracket (localMul G) (localAction G Y y) 0 ho sm sa
    (localMul_leftId G) (localAction_assoc G Y hm ha y) v w
  have h₂ : actionBracket (localMul G) v w = -(⁅v,w⁆ : G.model) :=
    (actionBracket_eq_neg_left (localMul G) sm (localMul_leftId G)
      (localMul_rightId G) v w).trans
      (congrArg (fun a : G.model => -a) (leftBracket_eq_groupLieAlgebra (G := G) v w))
  rw [h₁,h₂,localAction_fundamental_identification G Y ha y]
  exact map_neg (show G.model →L[ℂ] Y.model from
    mfderiv IG IY (fun g : G.carrier => g • y) 1) _

end Action


variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}


local instance higgsLieReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

local instance higgsLieFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model := Module.Finite.trans ℂ T.model

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => 𝓘(ℝ,H.model)
local notation "M" => 𝓘(ℝ,F)

namespace Reduction
open ClassicalBundles.Principal

variable (R : Reduction A D)


local notation "CH" => 𝓘(ℂ,H.model)
local notation "CG" => 𝓘(ℂ,G.model)


def dgroup : H.model →L[ℂ] G.model := mfderiv CH CG R.group 1

theorem dgroup_injective (hι : Function.Injective R.group) :
    Function.Injective R.dgroup := by
  intro a b h
  exact R.lie_injective hι ((R.lie_apply a).trans (h.trans (R.lie_apply b).symm))


omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model] in
theorem group_bracket [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    (mh : MDifferentiable (ModelWithCorners.prod CH CH) CH
      (fun p : H.carrier × H.carrier => p.1 * p.2))
    (mg : MDifferentiable (ModelWithCorners.prod CG CG) CG
      (fun p : G.carrier × G.carrier => p.1 * p.2))
    (ρ : H.carrier →* G.carrier) (hρ : MDifferentiable CH CG ρ) (a b : H.model) :
    let d : H.model →L[ℂ] G.model := mfderiv CH CG ρ 1
    d ⁅a,b⁆ = ⁅d a,d b⁆ := by
  intro d
  let _ : MulAction H.carrier G.carrier := MulAction.compHom G.carrier ρ
  have ha : HolomorphicAction H G :=
    mg.comp (hρ.prodMap mdifferentiable_id)
  have h₁ := orbit_bracket H G mh ha 1 a b
  have h₂ := orbit_bracket G G mg mg 1 (d a) (d b)
  have he (v : H.model) :
      (fun z => fundamental (localAction H G 1) z v) =ᶠ[𝓝 0]
        (fun z => fundamental (localAction G G 1) z (d v)) := by
    filter_upwards [localAction_fundamental_chart H G ha 1,
      localAction_fundamental_chart G G mg 1] with z hz hz'
    refine (hz v).trans (Eq.trans ?_ (hz' (d v)).symm)
    let y := decode G 1 z
    have h : MDifferentiable CG CG (fun g : G.carrier => g * y) :=
      mg.comp (mdifferentiable_id.prodMk mdifferentiable_const)
    have m : HasMFDerivAt CG CG (fun g : G.carrier => g * y) (ρ 1)
        (mfderiv CG CG (fun g : G.carrier => g * y) 1) := by
      rw [map_one]
      exact (h _).hasMFDerivAt
    have hc := (m.comp 1 (hρ 1).hasMFDerivAt).mfderiv
    exact congrArg (show G.model →L[ℂ] G.model from mfderiv CG CG (encode G 1) y)
      (DFunLike.congr_fun hc v)
  have hh : (fun h : H.carrier => h • (1:G.carrier)) = ρ :=
    funext fun h => mul_one (ρ h)
  have hg : (fun h : G.carrier => h • (1:G.carrier)) = id := funext mul_one
  rw [hh] at h₁
  rw [hg,mfderiv_id] at h₂
  apply neg_injective
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  unfold VectorField.lieBracket
  rw [(he a).fderiv_eq,(he b).fderiv_eq,(he a).self_of_nhds,(he b).self_of_nhds]

theorem dgroup_bracket (a b : H.model) :
    R.dgroup ⁅a,b⁆ = ⁅R.dgroup a,R.dgroup b⁆ := by
  let _ : LieGroup CH ⊤ H.carrier := Atlas.analyticLie (D := A)
  let _ : LieGroup CG ⊤ G.carrier := Atlas.analyticLie (D := D)
  exact group_bracket (H := H) (G := G) A.holMul D.holMul R.group R.hol a b


section Adjoint

variable {T : ComplexManifold.{u}} [Group T.carrier]
local notation "IT" => 𝓘(ℂ,T.model)

def ad (T : ComplexManifold.{u}) [Group T.carrier] (x : T.carrier) :
    T.model →L[ℂ] T.model :=
  mfderiv 𝓘(ℂ,T.model) 𝓘(ℂ,T.model) (fun g => MulAut.conj x g) 1

theorem ad_one (v : T.model) : ad T 1 v = v := by
  have he : (fun g : T.carrier => MulAut.conj 1 g) = id := by
    funext g
    simp
  unfold ad
  rw [he,mfderiv_id]
  rfl

variable [LieGroup 𝓘(ℂ,T.model) ⊤ T.carrier]

theorem conj_diff (x : T.carrier) :
    MDifferentiable IT IT (fun g => MulAut.conj x g) := by
  have h : ContMDiff IT IT ⊤ (fun g => x * g * x⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  exact h.mdifferentiable (by simp)

theorem ad_mul (x y : T.carrier) (v : T.model) :
    ad T (x*y) v = ad T x (ad T y v) := by
  let l := fun g => MulAut.conj x g
  let m := fun g => MulAut.conj y g
  have h : HasMFDerivAt IT IT l (m 1) (ad T x) := by
    rw [show m 1 = 1 from map_one _]
    exact (conj_diff (T := T) x _).hasMFDerivAt
  have he : l ∘ m = fun g => MulAut.conj (x*y) g := by
    funext g
    rw [map_mul]
    rfl
  have hc := (h.comp 1 (conj_diff (T := T) y 1).hasMFDerivAt).mfderiv
  change mfderiv IT IT (l ∘ m) 1 = _ at hc
  rw [he] at hc
  exact DFunLike.congr_fun hc v

end Adjoint

theorem dgroup_ad (h : H.carrier) (a : H.model) :
    R.dgroup (ad H h a) = ad G (R.group h) (R.dgroup a) := by
  let _ : LieGroup CH ⊤ H.carrier := Atlas.analyticLie (D := A)
  let _ : LieGroup CG ⊤ G.carrier := Atlas.analyticLie (D := D)
  let f := fun k => MulAut.conj h k
  let g := fun k => MulAut.conj (R.group h) k
  have hr : HasMFDerivAt CH CG R.group (f 1) R.dgroup := by
    rw [show f 1 = 1 from map_one _]
    exact (R.hol _).hasMFDerivAt
  have ht : HasMFDerivAt CG CG g (R.group 1) (ad G (R.group h)) := by
    rw [map_one]
    exact (conj_diff (T := G) _ _).hasMFDerivAt
  have h₁ := (hr.comp 1 (conj_diff (T := H) h 1).hasMFDerivAt).mfderiv
  have h₂ := (ht.comp 1 (R.hol 1).hasMFDerivAt).mfderiv
  have he : R.group ∘ f = g ∘ R.group := by
    funext k
    simp [f,g,MulAut.conj_apply]
  change mfderiv CH CG (R.group ∘ f) 1 = _ at h₁
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.symm.trans h₂) a


section Change

variable {T X : ComplexManifold.{u}} [Group T.carrier]
    [LieGroup 𝓘(ℂ,T.model) ⊤ T.carrier]

local notation "IT" => 𝓘(ℂ,T.model)
local notation "IX" => 𝓘(ℂ,X.model)
local notation "P₀" => ModelWithCorners.prod IX IT

theorem ad_smooth {g : X.carrier → T.carrier} {a : X.carrier → T.model} {x : X.carrier}
    (hg : ContMDiffAt IX IT ∞ g x) (ha : ContMDiffAt IX IT ∞ a x) :
    ContMDiffAt IX IT ∞ (fun y => ad T (g y) (a y)) x := by
  let p : X.carrier × T.model := (x,0)
  let f := fun z : X.carrier × T.model => conjugationInChart (G := T) (g z.1) z.2
  have h₁ : ContMDiffAt P₀ IT ∞ (fun z : X.carrier × T.model => g z.1) p :=
    hg.comp p contMDiffAt_fst
  have hh : ContMDiffAt IT IT ∞ (decode T 1) p.2 :=
    (decode_contMDiffAt_zero T 1).of_le le_top
  have hd : ContMDiffAt P₀ IT ∞ (fun z => decode T 1 z.2) p :=
    hh.comp p (f := Prod.snd) contMDiffAt_snd
  let c := fun z : X.carrier × T.model => g z.1 * decode T 1 z.2 * (g z.1)⁻¹
  have hc : ContMDiffAt P₀ IT ∞ c p := (h₁.mul hd).mul h₁.inv
  have he : ContMDiffAt IT IT ∞ (encode T 1) (c p) := by
    have hm : c p = 1 := by simp [c,p]
    rw [hm]
    have h : ContMDiffAt IT IT ∞ (chartAt T.model (1:T.carrier)) 1 :=
      contMDiffOn_chart.contMDiffAt ((chartAt T.model (1:T.carrier)).open_source.mem_nhds
        (mem_chart_source _ _))
    exact h.sub contMDiffAt_const
  have hf : ContMDiffAt P₀ IT ∞ f p := he.comp p hc
  let d := fun y : X.carrier => (⟨(y,(0:T.model)),((0:X.model),a y)⟩ :
    TangentBundle P₀ (X.carrier × T.model))
  have hs : ContMDiffAt IX (ModelWithCorners.tangent P₀) ∞ d x := by
    have hv : ContMDiff IX (ModelWithCorners.tangent IX) ∞ (fun y : X.carrier =>
        (⟨y,0⟩ : TangentBundle IX X.carrier)) := Bundle.contMDiff_zeroSection ℂ _
    have ht : ContMDiff (ModelWithCorners.tangent IT) (ModelWithCorners.tangent IT) ∞
        (fun z : T.model × T.model => (⟨z.1,z.2⟩ : TangentBundle IT T.model)) := by
      rw [chartedSpaceSelf_prod]
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm
    have hw : ContMDiffAt IX (ModelWithCorners.tangent IT) ∞
        (fun y => (⟨0,a y⟩ : TangentBundle IT T.model)) x :=
      (ht _).comp x (contMDiffAt_const.prodMk ha)
    have hu : ContMDiff (ModelWithCorners.prod (ModelWithCorners.tangent IX)
        (ModelWithCorners.tangent IT)) (ModelWithCorners.tangent P₀) ∞
        (equivTangentBundleProd IX X.carrier IT T.model).symm :=
      contMDiff_equivTangentBundleProd_symm
    exact (hu _).comp x ((hv _).prodMk hw)
  have hj : ContMDiffAt (ModelWithCorners.tangent P₀) (ModelWithCorners.tangent IT)
      ∞ (tangentMap P₀ IT f) (d x) :=
    hf.contMDiffAt_tangentMap (by simp)
  have hv := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) T.model IT _).comp x
    (hj.comp x hs)
  refine hv.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y : X.carrier => (y,(0:T.model))) (𝓝 x) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).tendsto x
  filter_upwards [ht.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1)
    (by simp)).mp (hf.of_le (by simp)))] with y hy
  have hi : HasMFDerivAt IT P₀ (fun z => (y,z)) (0:T.model)
      (ContinuousLinearMap.inr ℂ X.model T.model) :=
    (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
  have h := ((hy.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp 0 hi).mfderiv
  change mfderiv IT IT (conjugationInChart (G := T) (g y)) 0 = _ at h
  have hq : HasFDerivAt (conjugationInChart (G := T) (g y)) (ad T (g y)) (0:T.model) :=
    conjugationInChart_derivative (G := T) (g y)
  rw [mfderiv_eq_fderiv,hq.fderiv] at h
  exact DFunLike.congr_fun h (a y)

end Change
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
