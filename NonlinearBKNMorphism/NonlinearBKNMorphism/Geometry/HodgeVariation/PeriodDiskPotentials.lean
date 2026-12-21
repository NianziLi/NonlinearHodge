import NonlinearBKNMorphism.Geometry.HodgeVariation.HarmonicPeriodPotentials
import NonlinearBKNMorphism.Geometry.HodgeVariation.LocalPoissonReplacement
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Abel

open Filter Topology Set Metric NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.PeriodAtlas

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- Difference of two choices of path from a fixed basepoint to a common endpoint. -/
def jump (χ : ↥(realPeriodSpace x)) (p q : Path x y) : ℝ := χ.val (p.trans q.symm)

theorem jump_add (χ : ↥(realPeriodSpace x)) (p q r : Path x y) :
    jump χ p q + jump χ q r = jump χ p r := by
  have hχ : Period x χ.val := χ.property
  unfold jump
  rw [← hχ.2]
  apply hχ.1
  apply (Path.Homotopic.trans_assoc _ _ _).trans
  apply (Path.Homotopic.refl p).hcomp
  apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
  apply ((Path.Homotopic.symm_trans q).hcomp (Path.Homotopic.refl _)).trans
  exact Path.Homotopic.refl_trans _

theorem jump_move (χ : ↥(realPeriodSpace x)) {p q : Path x y} {p' q' : Path x z}
    (c : Path y z) (hp : (p.trans c).Homotopic p') (hq : (q.trans c).Homotopic q') :
    jump χ p' q' = jump χ p q := by
  have hχ : Period x χ.val := χ.property
  apply hχ.1
  apply (hp.hcomp hq.symm₂).symm.trans
  rw [Path.trans_symm]
  apply (Path.Homotopic.trans_assoc _ _ _).trans
  apply (Path.Homotopic.refl p).hcomp
  apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
  apply ((Path.Homotopic.trans_symm c).hcomp (Path.Homotopic.refl _)).trans
  exact Path.Homotopic.refl_trans _

/-- Any two paths between the same endpoints lying in a simply connected open
set are endpoint-homotopic in the ambient space. -/
private theorem inSetHomotopy {U : Set X} (hU : IsSimplyConnected U)
    (p q : Path y z) (hp : range p ⊆ U) (hq : range q ⊆ U) : p.Homotopic q := by
  let : SimplyConnectedSpace U := hU.simplyConnectedSpace
  let a : U := ⟨y,p.source ▸ hp (mem_range_self 0)⟩
  let b : U := ⟨z,p.target ▸ hp (mem_range_self 1)⟩
  let P : Path a b := ⟨⟨fun t => ⟨p t,hp (mem_range_self _)⟩,
    p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  let Q : Path a b := ⟨⟨fun t => ⟨q t,hq (mem_range_self _)⟩,
    q.continuous.subtype_mk _⟩,Subtype.ext q.source,Subtype.ext q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic P Q).map ⟨Subtype.val,continuous_subtype_val⟩

/-- A local choice of homotopy classes of paths to each point of U.
The values outside U are immaterial. -/
def Consistent (a : ∀ y, Path x y) (U : Set X) : Prop :=
  ∀ y ∈ U, ∀ z ∈ U, ∀ c : Path y z, range c ⊆ U → ((a y).trans c).Homotopic (a z)

theorem consistentPaths [PathConnectedSpace X] (x : X) {U : Set X}
    (hU : IsSimplyConnected U) : ∃ a : ∀ y, Path x y, Consistent a U := by
  classical
  obtain ⟨o,ho⟩ := hU.nonempty
  let p := PathConnectedSpace.somePath x o
  let q (y : X) (h : y ∈ U) := (hU.isPathConnected.joinedIn o ho y h).somePath
  have hq (y : X) (h : y ∈ U) : range (q y h) ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact (hU.isPathConnected.joinedIn o ho y h).somePath_mem t
  refine ⟨fun y => if h : y ∈ U then p.trans (q y h) else PathConnectedSpace.somePath x y, ?_⟩
  intro y hy z hz c hc
  dsimp only
  rw [dite_eq_left hy,dite_eq_left hz]
  apply (Path.Homotopic.trans_assoc _ _ _).trans
  apply (Path.Homotopic.refl p).hcomp
  apply inSetHomotopy hU _ _ _ (hq z hz)
  rw [Path.trans_range]
  exact union_subset (hq y hy) hc

theorem Consistent.locallyConstant [LocallyPathConnectedSpace X]
    {a b : ∀ y, Path x y} {U V : Set X} (ha : Consistent a U) (hb : Consistent b V)
    (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 y) (χ : ↥(realPeriodSpace x)) :
    ∀ᶠ z in 𝓝 y, jump χ (a z) (b z) = jump χ (a y) (b y) := by
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨c,hc⟩ := (show JoinedIn (U ∩ V) y z from hz)
  have hin : range c ⊆ U ∩ V := by rintro _ ⟨t,rfl⟩; exact hc t
  have hz' : z ∈ U ∩ V := c.target ▸ hc 1
  exact jump_move χ c
    (ha y (mem_of_mem_nhds hU) z hz'.1 c (hin.trans inter_subset_left))
    (hb y (mem_of_mem_nhds hV) z hz'.2 c (hin.trans inter_subset_right))


/- Real equivariant potential on the based path space. The partition gives
a continuous choice along each family of locally consistent paths. -/
variable {ι : Type*} [Fintype ι] (ρ : PartitionOfUnity ι X univ)
    (b : ι → ∀ y, Path x y)

def value (χ : ↥(realPeriodSpace x)) (y : X) (p : Path x y) : ℝ :=
  ∑ j, ρ j y * jump χ p (b j y)

theorem value_sub (χ : ↥(realPeriodSpace x)) (p q : Path x y) :
    value ρ b χ y p - value ρ b χ y q = jump χ p q := by
  have hsum : ∑ j, ρ j y = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ _)
  unfold value
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j, ρ j y * jump χ p q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub,← (jump_add χ p q (b j y)),add_sub_cancel_right]
    _ = jump χ p q := by rw [← Finset.sum_mul,hsum,one_mul]

theorem value_increment (χ : ↥(realPeriodSpace x)) {p q : Path x y} {p' q' : Path x z}
    (c : Path y z) (hp : (p.trans c).Homotopic p') (hq : (q.trans c).Homotopic q') :
    value ρ b χ z p' - value ρ b χ y p = value ρ b χ z q' - value ρ b χ y q := by
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  rw [value_sub,value_sub,jump_move χ c hp hq]

/-- Continue along the initial segment of a loop. The endpoint cast is only
at the starting point, so the target is literally the value at t. -/
def initial (p : Path x x) (t : I) : Path x (p t) :=
  (p.subpath 0 t).cast p.source.symm rfl

theorem initial_move (p : Path x x) (t s : I) :
    ((initial p t).trans (p.subpath t s)).Homotopic (initial p s) := by
  have h := (Path.Homotopic.subpath_trans_subpath p 0 t s).pathCast p.source.symm rfl
  rw [Path.cast_trans _ _ _ rfl _, Path.cast_rfl_rfl] at h
  exact h

theorem value_cast (χ : ↥(realPeriodSpace x)) (p : Path x y) (e : z = y) :
    value ρ b χ z (p.cast rfl e) = value ρ b χ y p := by
  subst z
  rfl

theorem initial_period (χ : ↥(realPeriodSpace x)) (p : Path x x) :
    value ρ b χ (p 1) (initial p 1) - value ρ b χ (p 0) (initial p 0) = χ.val p := by
  have hχ : Period x χ.val := χ.property
  rw [← value_cast ρ b χ (initial p 1) p.target.symm,
    ← value_cast ρ b χ (initial p 0) p.source.symm]
  have e1 : (initial p 1).cast rfl p.target.symm = p := by
    unfold initial
    rw [Path.subpath_zero_one]
    rfl
  have e0 : (initial p 0).cast rfl p.source.symm = Path.refl x := by
    unfold initial
    rw [Path.subpath_self]
    ext t
    exact p.source
  rw [e1,e0,value_sub]
  exact hχ.1 _ _ (Path.Homotopic.trans_refl p)

private theorem subpath_near (p : Path x x) (t : I) {U : Set X} (h : U ∈ 𝓝 (p t)) :
    ∀ᶠ s in 𝓝 t, range (p.subpath t s) ⊆ U := by
  have hh : Tendsto (fun s => uIcc t s) (𝓝 t) (𝓝 t).smallSets :=
    tendsto_const_nhds.uIcc tendsto_id
  filter_upwards [tendsto_smallSets_iff.mp hh _ (p.continuous.continuousAt h)] with s hs
  rw [Path.range_subpath]
  exact image_subset_iff.mpr hs

/-- The increments of value recover the prescribed character, with no
restriction on the regularity of a continuous loop. -/
theorem carries [LocallyPathConnectedSpace X]
    (U : X → Set X) (hU : ∀ y, U y ∈ 𝓝 y)
    (a : X → ∀ y, Path x y) (ha : ∀ y, Consistent (a y) (U y))
    (χ : ↥(realPeriodSpace x)) :
    CarriesRealPeriod (fun y z => value ρ b χ z (a y z)) χ.val := by
  constructor
  · intro y
    filter_upwards [eventually_eventually_nhds.mpr (hU y)] with z hz
    filter_upwards [(ha y).locallyConstant (ha z) hz (hU z) χ] with w hw
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    rw [value_sub,value_sub,hw]
  · intro p
    refine ⟨fun t => value ρ b χ (p t) (initial p t), initial_period ρ b χ p, ?_⟩
    intro t
    filter_upwards [subpath_near p t (hU (p t))] with s hs
    exact value_increment ρ b χ _ (initial_move p t s)
      (ha (p t) _ (mem_of_mem_nhds (hU _)) _ ((p.subpath t s).target ▸ hs (mem_range_self 1))
        _ hs)


/-- Cut off a chosen branch beyond the closed disk. The cutoff and branch
choices are made once, so the resulting assignment is linear in χ. -/
def branch [LocallyPathConnectedSpace X]
    {U : Set X} (hU : IsOpen U) (a : ∀ y, Path x y) (ha : Consistent a U)
    {D : ι → Set X} (hD : ∀ j, IsOpen (D j)) (hb : ∀ j, Consistent (b j) (D j))
    (hρ : ρ.IsSubordinate D)
    (w : C(X,ℝ)) (hw : tsupport w ⊆ U) : ↥(realPeriodSpace x) →ₗ[ℝ] C(X,ℝ) where
  toFun χ := ⟨fun y => w y * value ρ b χ y (a y), by
    simp only [value,Finset.mul_sum]
    apply continuous_finsetSum
    intro j _
    apply continuous_of_tsupport
    intro y hy
    have hyU : y ∈ U := hw (tsupport_mul_subset_left hy)
    have hyD : y ∈ D j := hρ j (tsupport_mul_subset_left (tsupport_mul_subset_right hy))
    apply (w.continuousAt y).mul
    apply ((ρ j).continuousAt y).mul
    exact continuousAt_const.congr
      ((ha.locallyConstant (hb j) (hU.mem_nhds hyU) ((hD j).mem_nhds hyD) χ).mono
        (fun _ h => h.symm))⟩
  map_add' χ ψ := by
    ext y
    change w y * value ρ b (χ+ψ) y (a y) =
      w y * value ρ b χ y (a y) + w y * value ρ b ψ y (a y)
    simp only [value,jump,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r χ := by
    ext y
    change w y * value ρ b (r • χ) y (a y) = r * (w y * value ρ b χ y (a y))
    simp only [value,jump,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def outer (a : UnitChart X) : Set X := a.e.source ∩ a.e ⁻¹' ball 0 2

theorem outer_open (a : UnitChart X) : IsOpen (outer a) :=
  a.e.isOpen_inter_preimage isOpen_ball

theorem outer_simplyConnected (a : UnitChart X)
    (h : closedBall (0:ℂ) 2 ⊆ a.e.target) : IsSimplyConnected (outer a) := by
  have hsub : outer a ⊆ a.e.source := inter_subset_left
  have he : a.e '' outer a = ball (0:ℂ) 2 := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    · intro hz
      have ht := h (ball_subset_closedBall hz)
      have e := a.e.right_inv ht
      refine ⟨a.e.symm z,⟨a.e.map_target ht,?_⟩,e⟩
      change a.e (a.e.symm z) ∈ ball (0:ℂ) 2
      rwa [e]
  let : ContractibleSpace (ball (0:ℂ) 2) :=
    (convex_ball (0:ℂ) 2).contractibleSpace ⟨0,mem_ball_self (by norm_num)⟩
  exact (a.e.homeomorphOfImageSubsetSource hsub he).toHomotopyEquiv.simplyConnectedSpace

theorem cutoff [T2Space X] [CompactSpace X] (a : UnitChart X) :
    ∃ w : C(X,ℝ), tsupport w ⊆ outer a ∧ ∀ y ∈ a.inside, w y = 1 := by
  have hc : IsCompact a.support := by
    rw [a.support_eq]
    exact (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn
      (a.e.symm.continuousOn.mono a.domain)
  have hsub : a.support ⊆ outer a := by
    intro y hy
    exact ⟨hy.1,closedBall_subset_ball (show (1:ℝ) < 2 by norm_num) hy.2⟩
  obtain ⟨w,hw,_,hs,_⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hc (outer_open a) hsub
  exact ⟨w,hs,fun _ hy => hw ⟨hy.1,ball_subset_closedBall hy.2⟩⟩


/-- Every homotopy-invariant additive real loop character has continuous
local primitives on the prescribed disks, varying linearly with the character.
The asserted germ identity and loop continuation record all period data. -/
theorem diskPotentials [ChartedSpace ℂ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (x : X) {n : ℕ} (a : ℕ → UnitChart X)
    (hcover : ∀ y, ∃ i ≤ n, y ∈ (a i).inside)
    (hbig : ∀ i, closedBall (0:ℂ) 2 ⊆ (a i).e.target) :
    ∃ H : ℕ → ↥(realPeriodSpace x) →ₗ[ℝ] C(X,ℝ),
      ∀ χ, ∃ V : X → X → ℝ, CarriesRealPeriod V χ.val ∧
        ∀ i ≤ n, ∀ y ∈ (a i).inside,
          ∀ᶠ z in 𝓝 y, V y z - V y y = H i χ z - H i χ y := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let D := fun j : Fin (n+1) => outer (a j)
  have hD : ∀ j, IsOpen (D j) := fun j => outer_open _
  have sub (i : ℕ) : (a i).inside ⊆ outer (a i) :=
    by
      intro y hy
      refine ⟨hy.1,?_⟩
      change (a i).e y ∈ ball (0:ℂ) 2
      exact ball_subset_ball (show (1:ℝ) ≤ 2 by norm_num) hy.2
  choose k hk hk' using hcover
  have hU (y : X) : outer (a (k y)) ∈ 𝓝 y :=
    (outer_open _).mem_nhds (sub _ (hk' y))
  have hcov : univ ⊆ ⋃ j, D j :=
    fun y _ => mem_iUnion.mpr ⟨⟨k y,Nat.lt_succ_of_le (hk y)⟩,sub _ (hk' y)⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ D hD hcov
  choose p hp using fun i => consistentPaths x (outer_simplyConnected (a i) (hbig i))
  choose w hw hw' using fun i => cutoff (a i)
  let b := fun j : Fin (n+1) => p j.val
  let H := fun i => branch ρ b (outer_open _) (p i) (hp i) hD
      (fun j => hp j.val) hρ (w i) (hw i)
  refine ⟨H, ?_⟩
  intro χ
  refine ⟨_,carries ρ b (fun y => outer (a (k y))) hU (fun y => p (k y))
    (fun y => hp (k y)) χ, ?_⟩
  intro i _ y hy
  have hi : outer (a i) ∈ 𝓝 y := (outer_open _).mem_nhds (sub i hy)
  filter_upwards [(a i).inside_open.mem_nhds hy,
    (hp (k y)).locallyConstant (hp i) (hU y) hi χ] with z hz he
  change value ρ b χ z (p (k y) z) - value ρ b χ y (p (k y) y) =
    w i z * value ρ b χ z (p i z) - w i y * value ρ b χ y (p i y)
  rw [hw' i z hz,hw' i y hy,one_mul,one_mul]
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  rw [value_sub,value_sub,he]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.PeriodAtlas
end
