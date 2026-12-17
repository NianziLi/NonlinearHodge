import ComplexFiberBundle.Geometry.PeriodMaps.CurveArcs
import ComplexFiberBundle.Topology.Coverings.UniversalDeck

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section
variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]

private theorem path_eq {x y : Y} (p q : Path x y) :
    pathClass p.toContinuousMap = pathClass q.toContinuousMap := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
  have h := square_relation (⟨H,H.continuous⟩ : C(I × I,Y)) (ContinuousMap.const I x)
    q.toContinuousMap p.toContinuousMap (ContinuousMap.const I y)
    H.source (fun t => H.apply_one t) (fun t => H.apply_zero t) H.target
  simpa only [pathClass_const,zero_add,add_zero] using h.symm

private theorem trans_class {x y z : Y} (p : Path x y) (q : Path y z) :
    pathClass (p.trans q).toContinuousMap =
      pathClass p.toContinuousMap + pathClass q.toContinuousMap := by
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  let r := (p.trans q).toContinuousMap
  have hm : r m = y := by
    change (p.trans q) m = y
    rw [Path.trans_apply,dite_eq_left (le_refl (1/2 : ℝ))]
    convert p.target using 2
    apply Subtype.ext
    change 2 * (1/2 : ℝ) = 1
    norm_num
  have h0 (a b : I) : subpath r a b 0 = r a := by
    change r (affineTime a b 0) = r a
    congr 1
    exact Subtype.ext (by simp [affineTime])
  have h1 (a b : I) : subpath r a b 1 = r b := by
    change r (affineTime a b 1) = r b
    congr 1
    exact Subtype.ext (by simp [affineTime])
  let u : Path x y := ⟨subpath r 0 m,(h0 0 m).trans (p.trans q).source,(h1 0 m).trans hm⟩
  let v : Path y z := ⟨subpath r m 1,(h0 m 1).trans hm,(h1 m 1).trans (p.trans q).target⟩
  have e := subpath_add r 0 m 1
  rw [subpath_zero_one] at e
  exact e.trans (congrArg₂ (· + ·) (path_eq u p) (path_eq v q))

/-- Local potentials with locally constant differences have a common
primitive on a simply connected, locally path connected space. -/
theorem globalPotential [LocallyPathConnectedSpace Y] {ι : Type*} (U : ι → Set Y)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ y, ∃ i, y ∈ U i)
    (w : ι → Y → ℂ) (hw : CompatiblePotentials U w) :
    ∃ F : Y → ℂ, ∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, F y - F x = w i y - w i x := by
  obtain ⟨D,hD⟩ := exists_descendPotentials U ho hc w hw
  let o := Classical.arbitrary Y
  let p := fun y => PathConnectedSpace.somePath o y
  refine ⟨fun y => D (pathClass (p y).toContinuousMap),fun i x hx => ?_⟩
  filter_upwards [pathComponentIn_mem_nhds ((ho i).mem_nhds hx)] with y hy
  have hxy : JoinedIn (U i) x y := hy
  let q := hxy.somePath
  have hq : D (pathClass q.toContinuousMap) = w i y - w i x := by
    have h := hD i q.toContinuousMap hxy.somePath_mem
    change D (pathClass q.toContinuousMap) = w i (q 1) - w i (q 0) at h
    rwa [q.target,q.source] at h
  rw [path_eq (p y) ((p x).trans q),trans_class,map_add,hq,add_sub_cancel_left]

end

/-- A locally constant scalar Čech cocycle splits on the universal cover.
The splitting functions are locally constant on their own open sets. -/
theorem splitLocallyConstant (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {ι : Type*} (O : ι → Opens Y)
    (cov : ∀ y, ∃ i, y ∈ O i) (r : ι → ι → Y → ℂ)
    (lc : ∀ i j y, y ∈ O i → y ∈ O j → ∀ᶠ z in 𝓝 y, r i j z = r i j y)
    (law : ∀ i j k y, y ∈ O i → y ∈ O j → y ∈ O k → r i k y = r i j y + r j k y) :
    ∃ f : ι → Y → ℂ, (∀ i y, y ∈ O i → ∀ᶠ z in 𝓝 y, f i z = f i y) ∧
      ∀ i j y, y ∈ O i → y ∈ O j → f j y - f i y = r i j y := by
  choose m hm using cov
  let w := fun i y => r (m y) i y
  have eq (i j y) (hi : y ∈ O i) (hj : y ∈ O j) :
      w j y = w i y + r i j y := law (m y) i j y (hm y) hi hj
  have hw : CompatiblePotentials (fun i => (O i : Set Y)) w := by
    intro i j y hi hj
    filter_upwards [(O i).isOpen.mem_nhds hi,(O j).isOpen.mem_nhds hj,lc i j y hi hj]
      with z hi' hj' hz
    rw [eq i j z hi' hj',eq i j y hi hj,hz,add_sub_add_right_eq_sub]
  obtain ⟨F,hF⟩ := globalPotential _ (fun i => (O i).isOpen) (fun y => ⟨m y,hm y⟩) w hw
  refine ⟨fun i y => w i y - F y,fun i y hi => ?_,fun i j y hi hj => ?_⟩
  · filter_upwards [hF i y hi] with z hz
    rw [show F z = (w i z - w i y) + F y from (sub_eq_iff_eq_add.mp hz)]
    abel
  · change w j y - F y - (w i y - F y) = r i j y
    rw [eq i j y hi hj]
    abel

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
