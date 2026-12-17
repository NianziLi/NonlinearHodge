import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import ComplexFiberBundle.Topology.Surfaces.SurfaceTreeAssembly
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open scoped unitInterval Topology ContinuousMap
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace FillingEdge
private def first (s : I) : I :=
  ⟨s.val / 2,by constructor <;> linarith [s.property.1,s.property.2]⟩

private def second (s : I) : I := σ (first s)

private lemma early (s : I) : edge () (first s) = stalk () false s := by
  rw [edge,Path.trans_apply,dite_eq_left (show (first s).val ≤ 1/2 by
    change s.val/2 ≤ 1/2; linarith [s.property.2])]
  apply congrArg (halfEdge () false)
  exact Subtype.ext (show 2 * (s.val / 2) = s.val by ring)

private lemma late (s : I) : edge () (second s) = stalk () true s := by
  by_cases h : s = 1
  · subst s
    have he : second 1 = first 1 := Subtype.ext (show 1 - (1:ℝ)/2 = 1/2 by norm_num)
    rw [he,early]
    exact (halfEdge () false).target.trans (halfEdge () true).target.symm
  have h' : ¬(second s).val ≤ 1/2 := by
    change ¬1 - s.val/2 ≤ 1/2
    have hs : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e => h (Subtype.ext e))
    linarith
  rw [edge,Path.trans_apply,dite_eq_right h',Path.symm_apply]
  apply congrArg (halfEdge () true)
  exact Subtype.ext (show 1 - (2 * (1 - s.val/2) - 1) = s.val by ring)

theorem onto : Function.Surjective (edge ()) := by
  intro z
  cases z with
  | l z =>
    rcases z with ⟨⟨⟩⟩
    exact ⟨0,(edge ()).source⟩
  | r z =>
    rcases z with ⟨⟨⟩⟩
    exact ⟨first 1,(early _).trans (halfEdge () false).target⟩
  | m z t h₀ h₁ =>
    rcases z with ⟨⟨⟨⟩,j⟩⟩
    cases j
    · exact ⟨first t,(early _).trans (Tube.bandMid _ _ _ t h₀ h₁)⟩
    · exact ⟨second t,(late _).trans (Tube.bandMid _ _ _ t h₀ h₁)⟩

private def stamp : Boundary → ℝ
  | .l _ => 0
  | .r _ => 1
  | .m z t _ _ => if z.val.2 then 2 - t.val else t.val

private lemma stamp_half (j : Bool) (t : I) (h : j = true → t ≠ 0) :
    stamp (halfEdge () j t) = if j then 2 - t.val else t.val := by
  by_cases ht : t = 0
  · subst t
    rw [Path.source]
    cases j
    · rfl
    · exact (h rfl rfl).elim
  by_cases hu : t = 1
  · subst t
    rw [Path.target]
    cases j <;> norm_num [stamp]
  change stamp (Tube.band (endA Unit) (endB Unit) (⟨((),j)⟩,t)) = _
  rw [Tube.bandMid _ _ _ t ht hu]
  rfl

private lemma stamp_edge (s : I) (h : s ≠ 1) : stamp (edge () s) = 2 * s.val := by
  rw [edge,Path.trans_apply]
  split
  · rw [stamp_half _ _ (by simp)]
    rfl
  · rw [Path.symm_apply,Function.comp_apply,stamp_half true]
    · change 2 - (1 - (2*s.val - 1)) = 2*s.val
      ring
    · intro _ he
      have he' : 1 - (2*s.val - 1) = 0 := congrArg Subtype.val he
      exact h (Subtype.ext (show s.val = 1 by linarith))

theorem edge_identifies (s t : I) (h : edge () s = edge () t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h₀ : edge () 0 = edge () 1 := (edge ()).source.trans (edge ()).target.symm
  have aux (x y : I) (hx : x ≠ 1) (hy : y ≠ 1) (he : edge () x = edge () y) :
      x = y := by
    have hs := congrArg stamp he
    rw [stamp_edge x hx,stamp_edge y hy] at hs
    exact Subtype.ext (by linarith)
  by_cases hs : s = 1
  · by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    exact Or.inr (.inr ⟨hs,aux t 0 ht zero_ne_one (h.symm.trans (hs.symm ▸ h₀.symm))⟩)
  by_cases ht : t = 1
  · subst t
    exact Or.inr (.inl ⟨aux s 0 hs zero_ne_one (h.trans h₀.symm),rfl⟩)
  exact Or.inl (aux s t hs ht h)

private lemma tested {Y : Type} [TopologicalSpace Y] {g : Boundary → Y}
    (h : Continuous (fun t => g (edge () t))) : Continuous g := by
  have h₁ : Continuous first := by unfold first; fun_prop
  have h₂ : Continuous second := unitInterval.continuous_symm.comp h₁
  apply Tube.test
  · exact continuous_of_discreteTopology
  · exact continuous_of_discreteTopology
  · let k (j : Isolated (Unit × Bool)) : C(I,Y) :=
      if j.val.2 then ⟨_,h.comp h₂⟩ else ⟨_,h.comp h₁⟩
    let A : C(Isolated (Unit × Bool),C(I,Y)) := ⟨k,continuous_of_discreteTopology⟩
    have he : (fun z => g (Tube.band (endA Unit) (endB Unit) z)) = ⇑A.uncurry := by
      funext z
      rcases z with ⟨⟨⟨⟨⟩,j⟩⟩,t⟩
      cases j
      · exact congrArg g (early t).symm
      · exact congrArg g (late t).symm
    rw [he]
    exact A.uncurry.continuous

theorem tested_prod {Y : Type} [TopologicalSpace Y] {g : Boundary × I → Y}
    (h : Continuous (fun z : I × I => g (edge () z.1,z.2))) : Continuous g := by
  let f : C(I × I,Y) := ⟨_,h⟩
  have hc (z : Boundary) : Continuous (fun t => g (z,t)) := by
    obtain ⟨s,rfl⟩ := onto z
    exact (f.curry s).continuous
  let G (z : Boundary) : C(I,Y) := ⟨_,hc z⟩
  have hG : Continuous G := tested (g := G) f.curry.continuous
  exact (ContinuousMap.uncurry ⟨G,hG⟩).continuous

end FillingEdge
end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open scoped unitInterval Topology ContinuousMap
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open Real

/-- Inward time r gives radius 1-r.  The angular interpolation has the
prescribed stalls at r = 0 but is strictly increasing for r > 0. -/
def fillRay (a : I → I) (t r : I) : RoundDisk :=
  ⟨(1-r.val) • (Circle.exp ((r.val*t.val + (1-r.val)*(a t).val)*(2*π)) : ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr r.property.2),Circle.norm_coe,mul_one]
    linarith [r.property.1]⟩

namespace FillingEdge

private def angle (a : I → I) (r t : I) :=
  (r.val*t.val + (1-r.val)*(a t).val)*(2*π)

variable {a : I → I}

lemma ray_norm (a : I → I) (t r : I) : ‖(fillRay a t r).val‖ = 1-r.val := by
  change ‖(1-r.val) • (Circle.exp (angle a r t) : ℂ)‖ = 1-r.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr r.property.2),
    Circle.norm_coe,mul_one]

lemma ray_cont (hc : Continuous a) :
    Continuous (fun p : I × I => fillRay a p.1 p.2) := by
  have h : Continuous (fun p : I × I => angle a p.2 p.1) := by unfold angle; fun_prop
  exact (show Continuous (fun p : I × I => 1-p.2.val) by fun_prop).smul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp h)) |>.subtype_mk _

lemma ray_base (a : I → I) (t : I) : fillRay a t 0 =
    (⟨(Circle.exp ((a t).val*(2*π)) : ℂ),sphere_subset_closedBall (Circle.exp _).property⟩ :
      RoundDisk) := by
  apply Subtype.ext
  simp [fillRay]

lemma ray_tip (a : I → I) (t : I) : fillRay a t 1 =
    (⟨0,mem_closedBall_self zero_le_one⟩ : RoundDisk) := by
  apply Subtype.ext
  simp [fillRay]

private lemma angle_zero (h : a 0 = 0) (r : I) : angle a r 0 = 0 := by simp [angle,h]

private lemma angle_one (h : a 1 = 1) (r : I) : angle a r 1 = 2*π := by
  simp [angle,h]

private lemma angle_strict (hm : Monotone a) {r : I} (hr : r ≠ 0) :
    StrictMono (angle a r) := by
  intro s t hst
  have hr' : 0 < r.val := lt_of_le_of_ne r.property.1 (fun he => hr (Subtype.ext he.symm))
  exact mul_lt_mul_of_pos_right
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (show s.val < t.val from hst) hr')
      (mul_le_mul_of_nonneg_left (show (a s).val ≤ (a t).val from hm hst.le)
        (sub_nonneg.mpr r.property.2))) Real.two_pi_pos

lemma same_ray (h₀ : a 0 = 0) (h₁ : a 1 = 1) {s t : I}
    (he : edge () s = edge () t) (r : I) : fillRay a s r = fillRay a t r := by
  have hr : fillRay a 0 r = fillRay a 1 r := by
    apply Subtype.ext
    change (1-r.val) • (Circle.exp (angle a r 0) : ℂ) =
      (1-r.val) • (Circle.exp (angle a r 1) : ℂ)
    rw [angle_zero h₀,angle_one h₁]
    simp
  rcases edge_identifies s t he with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h]
  · exact hr
  · exact hr.symm

lemma ray_unique (hm : Monotone a) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    {s t r : I} (hr : r ≠ 0) (hr' : r ≠ 1) (h : fillRay a s r = fillRay a t r) :
    edge () s = edge () t := by
  have hs : 1-r.val ≠ 0 := sub_ne_zero.mpr (fun he => hr' (Subtype.ext he.symm))
  have he : Circle.exp (angle a r s) = Circle.exp (angle a r t) := by
    apply Circle.ext
    exact smul_right_injective ℂ hs (congrArg Subtype.val h)
  have hm' := angle_strict hm hr
  have hb (u : I) (hu : u ≠ 1) : angle a r u ∈ Ico (0:ℝ) (2*π) := by
    rw [← angle_zero h₀ r,← angle_one h₁ r]
    exact ⟨hm'.monotone unitInterval.nonneg',
      hm' (lt_of_le_of_ne unitInterval.le_one' hu)⟩
  have aux (x y : I) (hx : x ≠ 1) (hy : y ≠ 1)
      (e : Circle.exp (angle a r x) = Circle.exp (angle a r y)) : x = y :=
    hm'.injective (Circle.exp_injOn_Ico (by simp) (hb x hx) (hb y hy) e)
  have e₀ : Circle.exp (angle a r 0) = Circle.exp (angle a r 1) := by
    rw [angle_zero h₀,angle_one h₁]; simp
  by_cases hse : s = 1
  · subst s
    by_cases hte : t = 1
    · rw [hte]
    rw [aux t 0 hte zero_ne_one (he.symm.trans e₀.symm),Path.target,Path.source]
  by_cases hte : t = 1
  · subst t
    rw [aux s 0 hse zero_ne_one (he.trans e₀.symm),Path.source,Path.target]
  rw [aux s t hse hte he]

lemma ray_onto (hc : Continuous a) (h₀ : a 0 = 0) (h₁ : a 1 = 1) (z : RoundDisk) :
    ∃ t r, fillRay a t r = z := by
  by_cases hz : z.val = 0
  · exact ⟨0,1,(ray_tip _ _).trans (Subtype.ext hz.symm)⟩
  let r : I := ⟨1-‖z.val‖,sub_nonneg.mpr (mem_closedBall_zero_iff.mp z.property),
    sub_le_self _ (norm_nonneg _)⟩
  let v := ‖z.val‖⁻¹ • z.val
  have hn : ‖v‖ = 1 := by
    rw [show v = ‖z.val‖⁻¹ • z.val from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let u : Circle := ⟨v,mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨s,hs,e⟩ := (Circle.periodic_exp.image_Icc Real.two_pi_pos 0).symm ▸
    (show u ∈ range Circle.exp from Circle.exp_surjective _)
  rw [zero_add] at hs
  have ha : Continuous (angle a r) := by unfold angle; fun_prop
  have hs' : s ∈ Icc (angle a r 0) (angle a r 1) := by
    rwa [angle_zero h₀,angle_one h₁]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from unitInterval.nonneg') ha.continuousOn hs'
  refine ⟨t,r,Subtype.ext ?_⟩
  change (1-r.val) • (Circle.exp (angle a r t) : ℂ) = z.val
  rw [ht,e,show 1 - r.val = ‖z.val‖ by change 1 - (1 - ‖z.val‖) = _; ring]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _

end FillingEdge
end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open scoped unitInterval Topology ContinuousMap
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {y : Y}

namespace FillingEdge

private def cone (p : Path y y) (z : I × I) : Filled p :=
  Tube.span (attach p) tip (edge () z.1) z.2

private lemma cone_cont (p : Path y y) : Continuous (cone p) :=
  (Tube.bandMap (attach p) tip).continuous.comp
    (((edge ()).continuous.comp continuous_fst).prodMk continuous_snd)

private def timeOf (p : Path y y) : Filled p → I
  | .l _ => 0
  | .r _ => 1
  | .m _ r _ _ => r

private lemma cone_time (p : Path y y) (t r : I) : timeOf p (cone p (t,r)) = r := by
  change timeOf p (Tube.band (attach p) tip (edge () t,r)) = r
  by_cases h₀ : r = 0
  · subst r; rw [Tube.bandZero]; rfl
  by_cases h₁ : r = 1
  · subst r; rw [Tube.bandOne]; rfl
  rw [Tube.bandMid _ _ _ _ h₀ h₁]
  rfl

private lemma cone_base (p : Path y y) (t : I) :
    cone p (t,0) = incl p (attach p (edge () t)) :=
  Tube.spanZero _ _ _

private lemma cone_tip (p : Path y y) (t : I) : cone p (t,1) = Tube.r ⟨()⟩ :=
  Tube.spanOne _ _ _

private lemma cone_test (p : Path y y) {k : Filled p → X} (h : Continuous (k ∘ cone p))
    (hw : Continuous (k ∘ incl p)) : Continuous k := by
  refine Tube.test hw continuous_of_discreteTopology ?_
  exact tested_prod (g := fun z => k (Tube.band (attach p) tip z)) h

variable (p : Path y y) (W : C(Y,X)) (D : C(RoundDisk,X)) (a : I → I)

private lemma radial_time (hi : ∀ z w : RoundDisk, ‖z.val‖ < 1 → D z = D w → z = w)
    {s t r u : I} (h : D (fillRay a s r) = D (fillRay a t u)) : r = u := by
  have hnorm (v w : I) (hw : w ≠ 0) : ‖(fillRay a v w).val‖ < 1 := by
    rw [ray_norm]
    exact sub_lt_self _ (show 0 < w.val from
      lt_of_le_of_ne w.property.1 (fun h => hw (Subtype.ext h.symm)))
  have eq (e : fillRay a s r = fillRay a t u) : r = u := by
    have he : ‖(fillRay a s r).val‖ = ‖(fillRay a t u).val‖ := by rw [e]
    rw [ray_norm,ray_norm] at he
    exact Subtype.ext (by linarith)
  by_cases hr : r = 0
  · by_cases hu : u = 0
    · exact hr.trans hu.symm
    exact eq (hi _ _ (hnorm t u hu) h.symm).symm
  exact eq (hi _ _ (hnorm s r hr) h)

private lemma cone_iff (hW : Function.Injective W)
    (hi : ∀ z w : RoundDisk, ‖z.val‖ < 1 → D z = D w → z = w)
    (hm : Monotone a) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (he : ∀ t, W (attach p (edge () t)) = D (fillRay a t 0)) (z w : I × I) :
    cone p z = cone p w ↔ D (fillRay a z.1 z.2) = D (fillRay a w.1 w.2) := by
  rcases z with ⟨s,r⟩
  rcases w with ⟨t,u⟩
  change cone p (s,r) = cone p (t,u) ↔ D (fillRay a s r) = D (fillRay a t u)
  have ht (h : cone p (s,r) = cone p (t,u)) : r = u :=
    (cone_time p s r).symm.trans ((congrArg (timeOf p) h).trans (cone_time p t u))
  by_cases e : r = u
  · subst u
    by_cases hr : r = 0
    · subst r
      rw [cone_base,cone_base,← he,← he,hW.eq_iff]
      exact ⟨fun h => Tube.l.inj h,fun h => congrArg (incl p) h⟩
    by_cases hr' : r = 1
    · subst r
      rw [cone_tip,cone_tip,ray_tip,ray_tip]
      exact iff_of_true rfl rfl
    change Tube.band (attach p) tip (edge () s,r) = Tube.band (attach p) tip (edge () t,r) ↔ _
    rw [Tube.bandMid _ _ _ _ hr hr',Tube.bandMid _ _ _ _ hr hr']
    constructor
    · intro h
      have hst : edge () s = edge () t := by injection h
      rw [same_ray h₀ h₁ hst]
    · intro h
      have hn : ‖(fillRay a s r).val‖ < 1 := by
        rw [ray_norm]
        exact sub_lt_self _ (show 0 < r.val from
          lt_of_le_of_ne r.property.1 (fun he => hr (Subtype.ext he.symm)))
      rw [ray_unique hm h₀ h₁ hr hr' (hi _ _ hn h)]
  exact ⟨fun h => (e (ht h)).elim,fun h => (e (radial_time D a hi h)).elim⟩

private lemma cone_hits (hW : Function.Injective W)
    (hb : ∀ x, x ∈ range W ↔ ∃ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 ∧ D z = x)
    (hc : Continuous a) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (he : ∀ t, W (attach p (edge () t)) = D (fillRay a t 0)) (v : Y) :
    ∃ t, attach p (edge () t) = v := by
  obtain ⟨z,hz,h⟩ := (hb (W v)).mp (mem_range_self v)
  obtain ⟨t,r,rfl⟩ := ray_onto hc h₀ h₁ z
  rw [mem_sphere_zero_iff_norm,ray_norm] at hz
  have hr : r = 0 := Subtype.ext (show r.val = 0 by linarith)
  subst r
  exact ⟨t,hW ((he t).trans h)⟩

private lemma cone_onto (p : Path y y) (hl : ∀ v, ∃ t, attach p (edge () t) = v) :
    Function.Surjective (cone p) := by
  intro x
  cases x with
  | l v =>
    obtain ⟨t,rfl⟩ := hl v
    exact ⟨(t,0),cone_base p t⟩
  | r v =>
    rcases v with ⟨⟨⟩⟩
    exact ⟨(0,1),cone_tip p 0⟩
  | m z r hr hr' =>
    obtain ⟨t,rfl⟩ := onto z
    exact ⟨(t,r),Tube.bandMid _ _ _ _ hr hr'⟩

end FillingEdge

open FillingEdge in
/-- A mapping cone can be filled by a characteristic disk even if the
attaching map pauses on closed intervals. On every interior circle the
angle is strictly increasing, so no interior points are identified. -/
theorem filledEquiv [T2Space X]
    (p : Path y y) (W : C(Y,X)) (hW : Function.Injective W)
    (D : C(RoundDisk,X)) (hD : Function.Surjective D)
    (hi : ∀ z w : RoundDisk, ‖z.val‖ < 1 → D z = D w → z = w)
    (hb : ∀ x, x ∈ range W ↔ ∃ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 ∧ D z = x)
    (a : I → I) (hc : Continuous a) (hm : Monotone a) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (he : ∀ t, W (attach p (edge () t)) =
      D ⟨(Circle.exp ((a t).val * (2 * Real.pi)) : ℂ),sphere_subset_closedBall (Circle.exp _).property⟩) :
    ∃ e : Filled p ≃ₜ X, (∀ z, e (incl p z) = W z) ∧
      e (Tube.r ⟨()⟩) = D ⟨0,mem_closedBall_self zero_le_one⟩ ∧
      ∀ t r, e (Tube.span (attach p) tip (edge () t) r) = D (fillRay a t r) := by
  have he' (t) : W (attach p (edge () t)) = D (fillRay a t 0) := by rw [he,ray_base]
  have hl := cone_hits p W D a hW hb hc h₀ h₁ he'
  have hs := cone_onto p hl
  let g (z : I × I) := D (fillRay a z.1 z.2)
  have cg : Continuous g := D.continuous.comp (ray_cont hc)
  have sg : Function.Surjective g := by
    intro x
    obtain ⟨z,rfl⟩ := hD x
    obtain ⟨t,r,rfl⟩ := ray_onto hc h₀ h₁ z
    exact ⟨(t,r),rfl⟩
  have eq (z w : I × I) : cone p z = cone p w ↔ g z = g w :=
    cone_iff p W D a hW hi hm h₀ h₁ he' z w
  choose u hu using fun x => hs x
  let k := g ∘ u
  have hk (z) : k (cone p z) = g z := (eq _ _).mp (hu _)
  have hkw (v) : k (incl p v) = W v := by
    obtain ⟨t,rfl⟩ := hl v
    rw [← cone_base,hk]
    exact (he' t).symm
  have ck : Continuous k := by
    apply cone_test p
    · rw [show k ∘ cone p = g from funext hk]; exact cg
    · rw [show k ∘ incl p = W from funext hkw]; exact W.continuous
  have bij : Function.Bijective k := by
    constructor
    · intro x y h
      exact (hu x).symm.trans (((eq _ _).mpr h).trans (hu y))
    · intro x
      obtain ⟨z,rfl⟩ := sg x
      exact ⟨_,hk z⟩
  let _ : CompactSpace (Filled p) := ⟨by rw [← Set.range_eq_univ.mpr hs]; exact isCompact_range (cone_cont p)⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k bij) ck
  refine ⟨e,hkw,?_,fun t r => hk (t,r)⟩
  change k (Tube.r ⟨()⟩) = _
  rw [← cone_tip p 0,hk]
  exact congrArg D (ray_tip a 0)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
