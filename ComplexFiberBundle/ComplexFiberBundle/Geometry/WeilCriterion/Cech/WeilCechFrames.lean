import ComplexFiberBundle.Geometry.WeilCriterion.WeilCorollary

/-! # Independence of the principal characteristic element under a change of frames -/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

namespace LiftedTransitions

variable {S ι G L : Type} [TopologicalSpace S] [Group G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {p : L →* G} {O : ι → Opens S} {g h : ι → ι → S → G}
  (A : LiftedTransitions p O g) (B : LiftedTransitions p O h)
  (u : ι → S → L) (hu : ∀ i, ContinuousOn (u i) (O i))
  (law : ∀ i j s, s ∈ O i → s ∈ O j → h i j s = p (u j s) * g i j s * (p (u i s))⁻¹)

/-- Use the lifted changes of frame to transport the old lifts to
the new transition functions. -/
def reframe : LiftedTransitions p O h where
  lift i j s := u j s * A.lift i j s * (u i s)⁻¹
  continuous i j := (((hu j).mono Set.inter_subset_right).mul
    (A.continuous i j)).mul ((hu i).mono Set.inter_subset_left).inv
  projects i j s hi hj := by
    rw [map_mul, map_mul, map_inv, A.projects i j s hi hj, law i j s hi hj]
  cocycle := B.cocycle

variable [TopologicalSpace G] [SimplyConnectedSpace L] (cover : IsCoveringMap p)
  (onto : Function.Surjective p)

/-- The new defect is conjugate to the old one. Centrality of the
covering kernel makes the two defects equal, including their torsion. -/
theorem obstruction_reframe (i j k : ι) (s : S)
    (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    (A.reframe B u hu law).obstruction cover onto i j k s = A.obstruction cover onto i j k s := by
  have same : (A.reframe B u hu law).defect i j k s = A.defect i j k s := by
    apply Subtype.ext
    have comm := Subgroup.mem_center_iff.mp
      (covering_kernel_le_center p cover (A.defect i j k s).property) (u k s)
    calc
      _ = u k s * (A.defect i j k s).val * (u k s)⁻¹ := by
        rw [defect_val _ i j k s hi hj hk, A.defect_val i j k s hi hj hk]
        simp only [reframe, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [comm, mul_inv_cancel_right]
  rw [obstruction, obstruction, same]

theorem cechCharacteristic_reframe [Fintype ι] (D : SurfaceTrace O)
    (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j)) :
    (∀ i, ContinuousOn (u i) (O i)) →
    (∀ i j s, s ∈ O i → s ∈ O j → h i j s = p (u j s) * g i j s * (p (u i s))⁻¹) →
    B.cechCharacteristic cover onto D = A.cechCharacteristic cover onto D := by
  intro cont eq
  rw [B.cechCharacteristic_change cover onto D (A.reframe B u cont eq) pair]
  letI := commFundamental p cover onto
  unfold cechCharacteristic
  apply congrArg Additive.toMul
  apply Finset.sum_congr rfl
  intro t _
  rw [A.obstruction_reframe B u cont eq cover onto t.i t.j t.k t.point
    t.mem.1 t.mem.2.1 t.mem.2.2]

end LiftedTransitions

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)

variable {G B : ComplexManifold} [Group G.carrier] [ChartedSpace ℂ B.carrier]
  {κ L : Type} [Fintype κ] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace L] {O : κ → Opens B.carrier}
  {g h : κ → κ → B.carrier → G.carrier}
  {change : κ → κ → B.carrier → ℂ →L[ℂ] ℂ}

/-- Frame independence on a fixed good cover. No compatible choice of
lifts of the old and new transitions is required. -/
theorem CurveCover.characteristic_changeFrame (F : CurveCover O change)
    (p : L →* G.carrier) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (gc : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)
    (hHol : ∀ i j, MDifferentiableOn IC J(G) (h i j) (O i ∩ O j))
    (hc : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → h j k s * h i j s = h i k s)
    (a : κ → B.carrier → G.carrier) (cont : ∀ i, ContinuousOn (a i) (O i))
    (law : ∀ i j s, s ∈ O i → s ∈ O j → h i j s = a j s * g i j s * (a i s)⁻¹) :
    F.characteristic p cover onto hHol hc = F.characteristic p cover onto gHol gc := by
  letI : LocallyPathConnectedSpace B.carrier := ChartedSpace.locallyPathConnectedSpace ℂ _
  choose u hu proj using fun i => LiftedTransitions.exists_on_overlap cover onto
    ((O i).isOpen.inter (O i).isOpen) (F.doubles i i) ((cont i).mono Set.inter_subset_left)
  apply (F.lifts p cover onto gHol gc).cechCharacteristic_reframe
    (F.lifts p cover onto hHol hc) u cover onto F.trace F.pair (fun i => (hu i).mono (fun _ hs => ⟨hs,hs⟩))
  intro i j s hi hj
  rw [proj i s ⟨hi,hi⟩, proj j s ⟨hj,hj⟩, law i j s hi hj]

end NonlinearHodge.PaperGeometry.Weil
