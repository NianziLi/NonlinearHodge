import NonlinearBKNMorphism.Geometry.Subfibrations.FlatReduction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Restriction to a principal subbundle

For every local section of the reduction, the ambient connection takes
values in the smaller Lie algebra precisely when its pullback to the
reduction does. For an injective structure group homomorphism we recover
the unique restricted principal connection.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}


local instance restrictReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

local instance restrictFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model := Module.Finite.trans ℂ T.model

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => 𝓘(ℝ,H.model)
local notation "M" => 𝓘(ℝ,F)

namespace Reduction
open ClassicalBundles.Principal

variable (R : Reduction A D) (Ω : PrincipalConnection D) {s : S.carrier}


local notation "CH" => 𝓘(ℂ,H.model)
local notation "CG" => 𝓘(ℂ,G.model)

def lie : H.model →L[ℝ] G.model := mfderiv L K R.group 1

theorem lie_apply (v : H.model) : R.lie v = mfderiv CH CG R.group 1 v :=
  real_mfderiv_complex (R.hol 1) (R.groupSmooth.mdifferentiable (by simp) 1) v

theorem vertical_map (p : Q) (a : H.model) :
    mfderiv M J R.map p (verticalVelocity A p a) =
      verticalVelocity D (R.map p) (R.lie a) := by
  let m : F →L[ℝ] E := mfderiv M J R.map p
  let v : H.model →L[ℝ] F := mfderiv L M (A.right p) 1
  let w : G.model →L[ℝ] E := mfderiv K J (D.right (R.map p)) 1
  have he : R.map ∘ A.right p = D.right (R.map p) ∘ R.group :=
    funext (R.equivariant p)
  have ha : MDifferentiable L M (A.right p) :=
    (A.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have hd : MDifferentiable K J (D.right (R.map p)) :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have hm : HasMFDerivAt M J R.map (A.right p 1) m := by
    rw [A.right_one]
    exact ((R.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hw : HasMFDerivAt K J (D.right (R.map p)) (R.group 1) w := by
    rw [map_one]
    exact (hd _).hasMFDerivAt
  have h₁ := (hm.comp 1 (ha 1).hasMFDerivAt).mfderiv
  have h₂ := (hw.comp 1 ((R.groupSmooth _).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [he] at h₁
  exact (congrArg m (vertical_eq A p a)).trans
    ((DFunLike.congr_fun (h₁.symm.trans h₂) a).trans (vertical_eq D _ _).symm)

theorem preserves_iff_sections :
    R.Preserves Ω ↔ ∀ (s : S.carrier) (c : Frame A s) (v : S.model),
      ∃ a : H.model, mfderiv CH CG R.group 1 a = sectionForm D Ω s (R.adapted c) v := by
  refine ⟨R.sectionForm_reduced Ω,?_⟩
  intro h p u
  let t := A.proj p
  have ht : ∃ c : Frame A t, c.sec t = p := by
    let c := (A.charts t).some
    exact ⟨changeFrame A c c.open_dom c.mem (fun _ h => h)
      (fun _ => c.coord p) contMDiffOn_const,c.recover p c.mem⟩
  obtain ⟨c,hc⟩ := ht
  let _ := A.smoothTotal
  have he : (sectionChart A t c).MDifferentiable (ModelWithCorners.prod B L) M :=
    ⟨(smooth_parametrization A t c).mdifferentiableOn (by simp),
      (smooth_parameters A t c).mdifferentiableOn (by simp)⟩
  obtain ⟨⟨v,a⟩,ha⟩ := he.mfderiv_surjective (sectionChart_mem A t c) u
  have hu : (show F from chartVelocity A t c v a) = (show F from u) :=
    (sectionChart_velocity A t c v a).symm.trans ha
  obtain ⟨b,hb⟩ := h t c v
  let l : F →L[ℝ] G.model :=
    (Ω.omega (R.map (c.sec t))).comp (mfderiv M J R.map (c.sec t))
  have hl : R.lie b = l (mfderiv B M c.sec t v) := by
    have hd := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds c.mem)).mdifferentiableAt (by simp)
    have hm := mfderiv_comp t ((R.smooth _).mdifferentiableAt (by simp)) hd
    exact (R.lie_apply b).trans (hb.trans
      (congrArg (Ω.omega (R.map (c.sec t))) (DFunLike.congr_fun hm v)))
  have hv : l (verticalVelocity A (c.sec t) a) = R.lie a :=
    (congrArg (Ω.omega (R.map (c.sec t))) (R.vertical_map (c.sec t) a)).trans
      (Ω.reproduces _ _)
  have hd : R.lie (b+a) = l u := by
    have hz : (show F from mfderiv B M c.sec t v) +
        (show F from verticalVelocity A (c.sec t) a) = (show F from u) := hu
    exact (map_add _ b a).trans ((congrArg₂ (· + ·) hl hv.symm).trans
      ((map_add l _ _).symm.trans (congrArg l hz)))
  refine ⟨b+a,(R.lie_apply _).symm.trans (hd.trans ?_)⟩
  change (Ω.omega (R.map (c.sec t))) (mfderiv M J R.map (c.sec t) (show F from u)) = _
  rw [hc]


theorem lie_injective (hι : Function.Injective R.group) : Function.Injective R.lie := by
  let _ := groupLie A
  let _ := groupLie D
  refine Coupling.Associated.injective_mfderiv_one R.group hι
    (R.groupSmooth.mdifferentiable (by simp)) ?_
  intro h
  exact ((show ContMDiff K K ∞ (fun z => R.group h * z) from
    contMDiff_const.mul contMDiff_id) 1).mdifferentiableAt (by simp)

theorem lie_adjoint (h : H.carrier) (a : H.model) :
    R.lie (mfderiv L L (fun k => h⁻¹ * k * h) 1 a) =
      mfderiv K K (fun k => (R.group h)⁻¹ * k * R.group h) 1 (R.lie a) := by
  let _ := groupLie A
  let _ := groupLie D
  let f := fun k => h⁻¹ * k * h
  let g := fun k => (R.group h)⁻¹ * k * R.group h
  have hf : ContMDiff L L ∞ f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hg : ContMDiff K K ∞ g := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hr : HasMFDerivAt L K R.group (f 1) R.lie := by
    rw [show f 1 = 1 by simp [f]]
    exact ((R.groupSmooth _).mdifferentiableAt (by simp)).hasMFDerivAt
  have ht : HasMFDerivAt K K g (R.group 1) (mfderiv K K g 1) := by
    rw [map_one]
    exact ((hg _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := (hr.comp 1 ((hf 1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h₂ := (ht.comp 1 ((R.groupSmooth 1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have he : R.group ∘ f = g ∘ R.group := by
    ext k
    simp [f,g]
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.symm.trans h₂) a


def pulled (p : Q) : F →L[ℝ] G.model :=
  (Ω.omega (R.map p)).comp (mfderiv M J R.map p)

theorem pulled_vertical (p : Q) (a : H.model) :
    R.pulled Ω p (verticalVelocity A p a) = R.lie a :=
  (congrArg (Ω.omega (R.map p)) (R.vertical_map p a)).trans (Ω.reproduces _ _)

theorem pulled_right (p : Q) (h : H.carrier) (v : F) :
    R.pulled Ω (A.right p h) (mfderiv M M (fun q => A.right q h) p v) =
    mfderiv K K (fun k => (R.group h)⁻¹ * k * R.group h) 1 (R.pulled Ω p v) := by
  let f := fun q => A.right q h
  let g := fun q => D.right q (R.group h)
  have hf : MDifferentiable M M f := (right_smooth A h).mdifferentiable (by simp)
  have hg : MDifferentiable J J g := (right_smooth D (R.group h)).mdifferentiable (by simp)
  have hr := R.smooth.mdifferentiable (by simp)
  have h₁ := mfderiv_comp p (hr (f p)) (hf p)
  have h₂ := mfderiv_comp p (hg (R.map p)) (hr p)
  have he : R.map ∘ f = g ∘ R.map := funext fun q => R.equivariant q h
  rw [he] at h₁
  have hw : (show E →L[ℝ] G.model from Ω.omega (R.map (f p))) =
      Ω.omega (g (R.map p)) := by
    change (show E →L[ℝ] G.model from Ω.omega (R.map (A.right p h))) = _
    rw [R.equivariant]
  refine (congrArg (fun l : E →L[ℝ] G.model =>
    l (mfderiv M J R.map (f p) (mfderiv M M f p v))) hw).trans ?_
  exact (congrArg (show E →L[ℝ] G.model from Ω.omega (g (R.map p)))
    (DFunLike.congr_fun (h₁.symm.trans h₂) v)).trans (Ω.equivariant _ _ _)

theorem pulled_smooth (r : G.model →L[ℝ] H.model) (p : Q) :
    ContDiffOn ℝ ∞ (fun w : F => ((r.comp (R.pulled Ω ((chartAt F p).symm w))).comp
      (mfderiv M M (chartAt F p).symm w) : F →L[ℝ] H.model))
      (chartAt F p).target := by
  let _ := A.smoothTotal
  let _ := D.smoothTotal
  let c := (A.charts (A.proj p)).some
  have he : (sectionChart A _ c).MDifferentiable (ModelWithCorners.prod B L) M :=
    ⟨(smooth_parametrization A _ c).mdifferentiableOn (by simp),
      (smooth_parameters A _ c).mdifferentiableOn (by simp)⟩
  let e : (S.model × H.model) ≃L[ℝ] F := he.mfderiv (sectionChart_mem A _ c)
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_surjective e.toLinearEquiv.toLinearMap e.surjective
  let d := chartAt F p
  rw [contDiffOn_clm_apply]
  intro v w hw
  have ht : ContMDiff (ModelWithCorners.tangent M) (ModelWithCorners.tangent M) ∞
      (fun z : F × F => (⟨z.1,z.2⟩ : TangentBundle M F)) := by
    rw [chartedSpaceSelf_prod]
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hv : ContMDiff M (ModelWithCorners.tangent M) ∞
      (fun z : F => (⟨z,v⟩ : TangentBundle M F)) :=
    ht.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : ContMDiffAt M M ∞ d.symm w :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds hw)
  have hc : ContMDiffAt (ModelWithCorners.tangent M) (ModelWithCorners.tangent M)
      ∞ (tangentMap M M d.symm) (⟨w,v⟩ : TangentBundle M F) :=
    hd.contMDiffAt_tangentMap (by simp)
  have ha := (R.smooth.contMDiff_tangentMap (m := ∞) (by simp) _).comp w (hc.comp w (hv w))
  have hb := (form_smooth Ω _).comp w ha
  exact (contMDiffAt_iff_contDiffAt.mp ((r.contMDiff _).comp w hb)).contDiffWithinAt


/-- Genuine restriction of principal connection forms, with the
pullback along the smooth inclusion and the actual Lie differential. -/
def Restricts (α : PrincipalConnection A) : Prop :=
  ∀ p : Q, ∀ v : F, R.lie (α.omega p v) = R.pulled Ω p v

theorem preserves_of_restricts (α : PrincipalConnection A) (hα : R.Restricts Ω α) :
    R.Preserves Ω := fun p v => ⟨α.omega p v,(R.lie_apply _).symm.trans (hα p v)⟩

theorem restriction_unique (hι : Function.Injective R.group)
    {α α' : PrincipalConnection A} (h : R.Restricts Ω α) (h' : R.Restricts Ω α') :
    α = α' := by
  have he : α.omega = α'.omega :=
    funext fun p => ContinuousLinearMap.ext fun v =>
      R.lie_injective hι ((h p v).trans (h' p v).symm)
  cases α
  cases α'
  rw [PrincipalConnection.mk.injEq]
  exact he

theorem restriction_exists (hι : Function.Injective R.group) (hΩ : R.Preserves Ω) :
    ∃! α : PrincipalConnection A, R.Restricts Ω α := by
  obtain ⟨l,hl⟩ := R.lie.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (R.lie_injective hι))
  let r := l.toContinuousLinearMap
  have hr (a : H.model) : r (R.lie a) = a := LinearMap.congr_fun hl a
  have h (p : Q) (u : F) : R.lie (r (R.pulled Ω p u)) = R.pulled Ω p u := by
    obtain ⟨a,ha⟩ := hΩ p u
    have he : R.lie a = R.pulled Ω p u := (R.lie_apply a).trans ha
    rw [← he,hr]
  let α : PrincipalConnection A := {
    omega := fun p => r.comp (R.pulled Ω p)
    smooth := R.pulled_smooth Ω r
    reproduces := fun p a => (congrArg r (R.pulled_vertical Ω p a)).trans (hr a)
    equivariant := by
      intro p g v
      apply R.lie_injective hι
      refine (h _ _).trans ((R.pulled_right Ω p g v).trans ?_)
      exact ((R.lie_adjoint g (r (R.pulled Ω p v))).trans
        (congrArg (show G.model →L[ℝ] G.model from
          mfderiv K K (fun k => (R.group g)⁻¹ * k * R.group g) 1) (h p v))).symm }
  have hα : R.Restricts Ω α := h
  exact ⟨α,hα,fun α' h' => R.restriction_unique Ω hι h' hα⟩

theorem restricts_iff_sections (hι : Function.Injective R.group) :
    (∃! α : PrincipalConnection A, R.Restricts Ω α) ↔
      ∀ (s : S.carrier) (c : Frame A s) (v : S.model),
        ∃ a : H.model, mfderiv CH CG R.group 1 a = sectionForm D Ω s (R.adapted c) v := by
  rw [← R.preserves_iff_sections]
  exact ⟨fun ⟨α,hα,_⟩ => R.preserves_of_restricts Ω α hα,R.restriction_exists Ω hι⟩

theorem restriction_flat (hι : Function.Injective R.group) (hf : FlatPrincipal D Ω)
    (α : PrincipalConnection A) (hα : R.Restricts Ω α) :
    FlatPrincipal A α := by
  obtain ⟨c,hc⟩ := R.parallel_frames Ω hι (R.preserves_of_restricts Ω α hα) hf
  intro t
  refine ⟨c t,?_⟩
  intro z hz v
  have hd := ((c t).smooth_sec.contMDiffAt
    ((c t).open_dom.mem_nhds hz)).mdifferentiableAt (by simp)
  have hm := mfderiv_comp z ((R.smooth _).mdifferentiableAt (by simp)) hd
  apply R.lie_injective hι
  exact (hα _ _).trans ((congrArg (Ω.omega (R.map ((c t).sec z)))
    (DFunLike.congr_fun hm.symm v)).trans ((hc t z hz v).trans (map_zero _).symm))



namespace FiberMap

variable {R} {Y Z : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
    [MulAction H.carrier Z.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    (i : R.FiberMap Z Y) (C : Atlas A Z) (ha : HolomorphicAction G Y)

local notation "U" => 𝓘(ℝ,S.model × Z.model)
local notation "V" => 𝓘(ℝ,S.model × Y.model)

/-- The map of associated bundles intertwines the actual descended
connections on both total spaces. -/
theorem connection_intertwines (α : PrincipalConnection A) (hα : R.Restricts Ω α)
    (x : C.Space) (v : S.model) :
    mfderiv U V (i.induced C ha) x ((C.connection α).lift x v) =
      ((R.ambient C ha).connection Ω).lift (i.induced C ha x) v := by
  let T := R.ambient C ha
  obtain ⟨p,z,u,rfl,hp,hu,hw⟩ := (C.horizontal_iff_representative α x v _).mp (C.connection_lift α x v).symm
  have hr := (R.smooth p).mdifferentiableAt (by simp)
  have hp' : (show S.model from mfderiv J B D.proj (R.map p) (mfderiv M J R.map p u)) = v := by
    have h := mfderiv_comp p ((D.smoothProj _).mdifferentiableAt (by simp)) hr
    rw [show D.proj ∘ R.map = A.proj from funext R.over] at h
    exact (DFunLike.congr_fun h.symm u).trans hp
  have hu' : Ω.omega (R.map p) (mfderiv M J R.map p u) = 0 := by
    exact (hα p u).symm.trans ((congrArg R.lie hu).trans (map_zero R.lie))
  have h₁ := mfderiv_comp p
    ((i.smooth_induced C ha _).mdifferentiableAt (by simp))
    ((C.orbitClass_smooth z p).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp p
    ((T.orbitClass_smooth (i.incl z) _).mdifferentiableAt (by simp)) hr
  have he : i.induced C ha ∘ C.orbitClass z = T.orbitClass (i.incl z) ∘ R.map := rfl
  rw [he] at h₁
  exact (congrArg (mfderiv U V (i.induced C ha) (C.orbitClass z p)) hw.symm).trans
    ((DFunLike.congr_fun (h₁.symm.trans h₂) u).trans
      ((T.horizontal_descent Ω _ _ _ _ hp' hu').trans (T.connection_lift Ω _ _).symm))

end FiberMap
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
