import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedCharts

/-!
# The projective action of a continuously varying matrix

We use the two affine charts on the Riemann sphere. Representatives
of its points are used only for the value of the action. Continuity
follows from local normalized columns on the two charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

/-- Homogeneous coordinates, with an arbitrary value at zero. -/
def ray (v : F) : Sphere :=
  if v.2 = 0 then OnePoint.infty else ↑(v.1/v.2)

def col : Bool → ℂ → F
  | false, w => (w,1)
  | true, w => (1,w)

def den : Bool → F → ℂ
  | false, v => v.2
  | true, v => v.1

theorem col_ne (i : Bool) (w : ℂ) : col i w ≠ 0 := by
  cases i <;> simp [col]

theorem ray_col (i : Bool) (w : ℂ) : ray (col i w) = (Twisted.coord i).symm w := by
  cases i
  · change (if (1:ℂ) = 0 then OnePoint.infty else (↑(w/1) : Sphere)) = ↑w
    rw [ite_eq_right one_ne_zero,div_one]
  · change (if w = 0 then OnePoint.infty else (↑(1/w) : Sphere)) = switchChart ↑w
    rcases eq_or_ne w 0 with rfl|hw
    · rw [ite_eq_left rfl,switch_zero]
    rw [ite_eq_right hw,switch_coe hw,one_div]

theorem ray_scale (v : F) (a : ℂ) (ha : a ≠ 0) : ray (a • v) = ray v := by
  change (if a*v.2 = 0 then OnePoint.infty else (↑(a*v.1 / (a*v.2)) : Sphere)) = _
  by_cases hz : v.2 = 0
  · rw [ray,hz,mul_zero,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right (mul_ne_zero ha hz),mul_div_mul_left _ _ ha,ray,ite_eq_right hz]

theorem ray_eq {v w : F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ray v = ray w ↔ ∃ a : ℂ, a ≠ 0 ∧ v = a • w := by
  constructor
  · intro e
    unfold ray at e
    by_cases hz : v.2 = 0
    · rw [ite_eq_left hz] at e
      have hz' : w.2 = 0 := by
        by_contra hn
        rw [ite_eq_right hn] at e
        exact OnePoint.coe_ne_infty _ e.symm
      have hv' : v.1 ≠ 0 := fun h => hv (Prod.ext h hz)
      have hw' : w.1 ≠ 0 := fun h => hw (Prod.ext h hz')
      refine ⟨v.1/w.1,div_ne_zero hv' hw',Prod.ext (div_mul_cancel₀ _ hw').symm ?_⟩
      change v.2 = v.1/w.1 * w.2
      rw [hz,hz',mul_zero]
    rw [ite_eq_right hz] at e
    have hz' : w.2 ≠ 0 := by
      intro hn
      rw [ite_eq_left hn] at e
      exact OnePoint.coe_ne_infty _ e
    rw [ite_eq_right hz'] at e
    have he := (div_eq_div_iff hz hz').mp (OnePoint.coe_injective e)
    refine ⟨v.2/w.2,div_ne_zero hz hz',Prod.ext ?_ (div_mul_cancel₀ _ hz').symm⟩
    change v.1 = v.2/w.2 * w.1
    rw [div_mul_eq_mul_div,eq_div_iff hz',he,mul_comm w.1]
  · rintro ⟨a,ha,rfl⟩
    exact ray_scale w a ha

theorem ray_coord (i : Bool) (v : F) :
    Twisted.coord i (ray v) = den (!i) v / den i v := by
  cases i
  · change affineChart (ray v) = v.1/v.2
    by_cases h : v.2 = 0
    · rw [ray,ite_eq_left h,h,div_zero];rfl
    rw [ray,ite_eq_right h];rfl
  · change affineChart (switchChart (ray v)) = v.2/v.1
    rw [affine_switch,← inv_div]
    apply congrArg Inv.inv
    by_cases h : v.2 = 0
    · rw [ray,ite_eq_left h,h,div_zero];rfl
    rw [ray,ite_eq_right h];rfl

theorem ray_mem (i : Bool) {v : F} (hv : v ≠ 0) :
    ray v ∈ (Twisted.coord i).source ↔ den i v ≠ 0 := by
  cases i
  · change ray v ≠ OnePoint.infty ↔ v.2 ≠ 0
    by_cases h : v.2 = 0
    · simp [ray,h]
    rw [ray,ite_eq_right h]
    exact iff_of_true (OnePoint.coe_ne_infty _) h
  · change (ray v ∈ univ ∧ switchChart (ray v) ≠ OnePoint.infty) ↔ v.1 ≠ 0
    by_cases h : v.2 = 0
    · rw [ray,ite_eq_left h,switch_infty]
      exact iff_of_true ⟨mem_univ _,OnePoint.coe_ne_infty _⟩ (fun e => hv (Prod.ext e h))
    rw [ray,ite_eq_right h]
    by_cases g : v.1 = 0
    · rw [g,zero_div,switch_zero];simp
    rw [switch_coe (div_ne_zero g h)]
    exact iff_of_true ⟨mem_univ _,OnePoint.coe_ne_infty _⟩ g

theorem ray_continuousAt {v : F} (hv : v ≠ 0) : ContinuousAt ray v := by
  obtain ⟨i,hi⟩ := Twisted.coord_cover (ray v)
  have h (j : Bool) : ContinuousAt (den j) v := by
    cases j
    · exact continuousAt_snd
    · exact continuousAt_fst
  have hn := (ray_mem i hv).mp hi
  have hd := ((h (!i)).div (h i) hn)
  apply (((Twisted.coord i).continuousAt_symm (Twisted.coord_target i _)).comp hd).congr
  filter_upwards [eventually_ne_nhds hv,(h i).eventually_ne hn] with w hw h'
  exact (congrArg (Twisted.coord i).symm (ray_coord i w)).symm.trans
    ((Twisted.coord i).left_inv ((ray_mem i hw).mpr h'))

def rep (p : Sphere) : F :=
  col (Twisted.coord_cover p).choose (Twisted.coord (Twisted.coord_cover p).choose p)

theorem rep_ne (p : Sphere) : rep p ≠ 0 := col_ne _ _

theorem ray_rep (p : Sphere) : ray (rep p) = p := by
  unfold rep
  rw [ray_col]
  exact (Twisted.coord _).left_inv (Twisted.coord_cover p).choose_spec

def act (M : F →L[ℂ] F) (p : Sphere) := ray (M (rep p))

theorem act_ray (M : F →L[ℂ] F) {v : F} (hv : v ≠ 0) :
    act M (ray v) = ray (M v) := by
  obtain ⟨a,ha,he⟩ := (ray_eq (rep_ne (ray v)) hv).mp (ray_rep _)
  rw [act,he,map_smul,ray_scale _ _ ha]

theorem act_continuousAt {X : Type*} [TopologicalSpace X] {x : X}
    {M : X → F →L[ℂ] F} {p : X → Sphere}
    (hm : ContinuousAt M x) (hp : ContinuousAt p x) (hi : Function.Injective (M x)) :
    ContinuousAt (fun y => act (M y) (p y)) x := by
  obtain ⟨i,h⟩ := Twisted.coord_cover (p x)
  have hc : Continuous (col i) := by cases i <;> unfold col <;> fun_prop
  have hu := hm.clm_apply (hc.continuousAt.comp (((Twisted.coord i).continuousAt h).comp hp))
  have he : ContinuousAt (fun y => ray (M y (col i (Twisted.coord i (p y))))) x :=
    (ray_continuousAt ((map_ne_zero_iff _ hi).mpr (col_ne i _))).comp
      (f := fun y => M y (col i (Twisted.coord i (p y)))) hu
  apply he.congr
  filter_upwards [hp.eventually ((Twisted.coord i).open_source.eventually_mem h)] with y hy
  rw [← act_ray (M y) (col_ne i (Twisted.coord i (p y))),ray_col,(Twisted.coord i).left_inv hy]

end NonlinearBKNMorphism.Polarized.Jumping.Ruled
