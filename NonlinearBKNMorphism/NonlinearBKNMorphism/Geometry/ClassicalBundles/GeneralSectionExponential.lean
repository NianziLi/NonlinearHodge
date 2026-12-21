import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalFrame
import NonlinearBKNMorphism.Geometry.ClassicalBundles.SectionExponential

/-!
# The exponential section chart for a general principal bundle

We restrict the exponential to a patch on which its inverse is
holomorphic. In these coordinates the derivative of the section chart
at the zero section agrees with the principal horizontal-lift formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.ClassicalBundles.Principal

open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Subfibrations
open Set Filter
open scoped Manifold Topology ContDiff

universe u

variable {S G : ComplexManifold.{u}} [Group G.carrier] {P V : Type u}
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace V P]
    (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P V)
    (s : S.carrier) (i : Frame D s)

local notation "R" => 𝓘(ℝ,S.model)
local notation "T" => 𝓘(ℝ,G.model)
local notation "C" => 𝓘(ℂ,G.model)
local notation "J" => 𝓘(ℝ,V)
local notation "K" => (ModelWithCorners.prod R T)
local notation "e₁" => chartAt G.model (1 : G.carrier)
local notation "q" => exponential D


def logDomain : Set G.carrier := (q).e.target ∩
  interior {x | MDifferentiableAt C C (q).e.symm x}

theorem logDomain_open : IsOpen (logDomain D) := (q).e.open_target.inter isOpen_interior

theorem logDomain_one : 1 ∈ logDomain D := ⟨(q).one_mem,mem_interior_iff_mem_nhds.mpr (q).inv⟩

def expDomain := (q).e.source ∩ (q).e ⁻¹' logDomain D

theorem expDomain_open : IsOpen (expDomain D) :=
  (q).e.isOpen_inter_preimage (logDomain_open D)

theorem expDomain_zero : 0 ∈ expDomain D :=
  ⟨(q).mem,show (q).e 0 ∈ logDomain D by rw [(q).zero]; exact logDomain_one D⟩

theorem smooth_logDomain : ContMDiffOn T T ∞ (q).e.symm (logDomain D) := by
  apply smoothOn_of_complex (logDomain_open D)
  apply holomorphic_smoothOn (logDomain_open D)
  intro x hx
  exact (show MDifferentiableAt C C (q).e.symm x from interior_subset hx.2).mdifferentiableWithinAt

def expImage := {p : P | D.proj p ∈ i.dom ∧ i.coord p ∈ logDomain D}

theorem expImage_open : IsOpen (expImage D s i) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hn : D.proj ⁻¹' i.dom ∈ 𝓝 p :=
    (D.smoothProj p).continuousAt.preimage_mem_nhds (i.open_dom.mem_nhds hp.1)
  exact inter_mem hn ((i.smooth_coord.continuousOn.continuousAt hn).preimage_mem_nhds
    ((logDomain_open D).mem_nhds hp.2))

theorem smooth_expSection :
    ContMDiffOn K J ∞ (fun x : S.carrier × G.model => D.right (i.sec x.1) ((q).e x.2))
      (i.dom ×ˢ expDomain D) := by
  have ha : ContMDiffOn K R ∞ Prod.fst (i.dom ×ˢ expDomain D) := contMDiff_fst.contMDiffOn
  have hb : ContMDiffOn K T ∞ Prod.snd (i.dom ×ˢ expDomain D) := contMDiff_snd.contMDiffOn
  exact D.smoothRight.comp_contMDiffOn
    ((i.smooth_sec.comp ha (fun _ h => h.1)).prodMk
      ((smooth_of_complex (holomorphic_smooth (q).hol)).comp_contMDiffOn hb))

theorem smooth_expParameters :
    ContMDiffOn J K ∞ (fun p => (D.proj p,(q).e.symm (i.coord p))) (expImage D s i) := by
  have h : ContMDiffOn J T ∞ i.coord (expImage D s i) :=
    i.smooth_coord.mono fun _ hp => hp.1
  exact D.smoothProj.contMDiffOn.prodMk ((smooth_logDomain D).comp h (fun _ hp => hp.2))


/-- The principal section parametrization (t,z) ↦ u(t) exp(z). -/
def exponentialSection : OpenPartialHomeomorph (S.carrier × G.model) P where
  toFun x := D.right (i.sec x.1) ((q).e x.2)
  invFun p := (D.proj p,(q).e.symm (i.coord p))
  source := i.dom ×ˢ expDomain D
  target := expImage D s i
  map_source' := by
    intro x hx
    change D.proj (D.right _ _) ∈ _ ∧ i.coord (D.right _ _) ∈ _
    rw [D.over,i.over _ hx.1,i.coord_sec _ hx.1]
    exact ⟨hx.1,hx.2.2⟩
  map_target' := by
    intro p hp
    refine ⟨hp.1,(q).e.map_target hp.2.1,?_⟩
    change (q).e ((q).e.symm (i.coord p)) ∈ logDomain D
    rw [(q).e.right_inv hp.2.1]
    exact hp.2
  left_inv' := by
    intro x hx
    simp only [D.over,i.over _ hx.1,i.coord_sec _ hx.1,(q).e.left_inv hx.2.1]
  right_inv' := by
    intro p hp
    simp only [(q).e.right_inv hp.2.1,i.recover _ hp.1]
  open_source := i.open_dom.prod (expDomain_open D)
  open_target := expImage_open D s i
  continuousOn_toFun := (smooth_expSection D s i).continuousOn
  continuousOn_invFun := (smooth_expParameters D s i).continuousOn

theorem exponentialSection_apply (t : S.carrier) (z : G.model) :
    exponentialSection D s i (t,z) = D.right (i.sec t) ((q).e z) := rfl

theorem exponentialSection_inverse (p : P) :
    (exponentialSection D s i).symm p = (D.proj p,(q).e.symm (i.coord p)) := rfl

theorem exponentialSection_mem : (s,0) ∈ (exponentialSection D s i).source :=
  ⟨i.mem,expDomain_zero D⟩

theorem exponentialSection_zero (t : S.carrier) :
    exponentialSection D s i (t,0) = i.sec t := by
  rw [exponentialSection_apply,(q).zero,D.right_one]


private def toSectionCoords (x : S.carrier × G.model) :=
  (x.1, (q).original x.2 + e₁ 1)

private theorem toSectionCoords_zero : toSectionCoords D (s,0) = (s,e₁ 1) := by
  simp [toSectionCoords,(q).original_zero]

private theorem toSectionCoords_deriv :
    HasMFDerivAt K K (toSectionCoords D) (s,0)
      (ContinuousLinearMap.id ℝ (S.model × G.model)) := by
  have hd : HasMFDerivAt T T (fun z => (q).original z + e₁ 1) 0
      (ContinuousLinearMap.id ℝ G.model) :=
    (((q).original_velocity.add_const (e₁ 1)).restrictScalars ℝ).hasMFDerivAt
  exact (hasMFDerivAt_fst (I := R) (I' := T) (s,0)).prodMk
    (hd.comp (s,0) (hasMFDerivAt_snd (I := R) (I' := T) (s,0)))

private theorem toSectionCoords_germ :
    exponentialSection D s i =ᶠ[𝓝 (s,0)] sectionChart D s i ∘ toSectionCoords D := by
  have h : Tendsto Prod.snd (𝓝 (s,(0 : G.model))) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [h.eventually (q).in_original] with x hx
  change D.right (i.sec x.1) ((q).e x.2) =
    D.right (i.sec x.1) ((e₁).symm ((e₁ ((q).e x.2) - e₁ 1) + e₁ 1))
  rw [sub_add_cancel,(e₁).left_inv hx]

theorem exponentialSection_velocity (v : S.model) (a : G.model) :
    mfderiv K J (exponentialSection D s i) (s,0) (v,a) = chartVelocity D s i v a := by
  have h : MDifferentiableAt K J (sectionChart D s i) (toSectionCoords D (s,0)) := by
    rw [toSectionCoords_zero]
    exact sectionChart_diff D s i
  have hd := h.hasMFDerivAt.comp (s,0) (toSectionCoords_deriv D s)
  have hd' := hd.congr_of_eventuallyEq (toSectionCoords_germ D s i)
  refine (DFunLike.congr_fun hd'.mfderiv (v,a)).trans ?_
  change (show V from mfderiv K J (sectionChart D s i) (toSectionCoords D (s,0)) (v,a)) = _
  rw [toSectionCoords_zero,sectionChart_velocity]

theorem exponentialSection_horizontal_iff (A : PrincipalConnection D) (v : S.model)
    (a : G.model) :
    A.omega (i.sec s) (mfderiv K J (exponentialSection D s i) (s,0) (v,a)) = 0 ↔
      a = -sectionForm D A s i v := by
  rw [exponentialSection_velocity]
  exact horizontal_iff D A s i v a

end NonlinearBKNMorphism.ClassicalBundles.Principal
