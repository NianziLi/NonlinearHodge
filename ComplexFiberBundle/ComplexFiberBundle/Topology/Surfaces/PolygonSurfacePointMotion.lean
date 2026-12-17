import ComplexFiberBundle.Topology.Surfaces.CommutatorVertexDiskChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
Li and Sheng, arXiv:2602.13838v3, proof of Lemma 3.23, line 1455.
Identify the barycentric disk of PolygonFaceHomology with the fan used
for the vertex chart, retaining the oriented parameter on each side.
The disk identification also applies to the four-sided disk in genus zero.
-/

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

theorem diskTriangleCoordinates (x : Disk g) (i : Side g) (hi : triangle i x.val) :
    x.val = tri i (x.val (some i)) (x.val (some (nextSide i))) ∧
    x.val (some i) + x.val (some (nextSide i)) ≤ 1 := by
  let a := x.val (some i)
  let b := x.val (some (nextSide i))
  let c := x.val none
  have h : x.val = fun k : Node g =>
      (if k = some i then a else 0) +
      (if k = some (nextSide i) then b else 0) +
      (if k = none then c else 0) := by
    funext k
    cases k with
    | none => simp [c]
    | some j =>
      by_cases hj : j = i
      · subst j
        simp [a, (fan_next_ne i).symm]
      by_cases hn : j = nextSide i
      · subst j
        simp [b, fan_next_ne i]
      · simp [hj, hn, hi j hj hn]
  have hs := x.property.2.1
  rw [h] at hs
  simp [Finset.sum_add_distrib] at hs
  have hc : c = 1 - a - b := by linarith
  have hn : 0 ≤ c := x.property.1 none
  change x.val = tri i a b ∧ a + b ≤ 1
  constructor
  · rw [hc] at h
    exact h
  · linarith

def diskToFan (x : Disk g) : Fan g :=
  ⟨x.val, by
    obtain ⟨i, hi⟩ := x.property.2.2
    obtain ⟨he, hl⟩ := diskTriangleCoordinates x i hi
    exact ⟨i, x.val (some i), x.val (some (nextSide i)),
      x.property.1 _, x.property.1 _, hl, he⟩⟩

def fanToDisk (x : Fan g) : Disk g :=
  ⟨x.val, by
    obtain ⟨i, a, b, ha, hb, hab, he⟩ := x.property
    rw [he]
    refine ⟨?_, ?_, i, ?_⟩
    · intro k
      have hc : 0 ≤ 1 - a - b := by linarith
      unfold tri
      split_ifs <;> linarith
    · simp [tri, Finset.sum_add_distrib]
    · intro j hj hn
      simp [tri, hj, hn]⟩

/-- Both disks have the same coordinates and the induced product topology. -/
def diskFanHomeomorph (g : ℕ) : Disk g ≃ₜ Fan g where
  toFun := diskToFan
  invFun := fanToDisk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact (continuous_subtype_val : Continuous (fun x : Disk g => x.val)).subtype_mk
      (fun x => (diskToFan x).property)
  continuous_invFun := by
    exact (continuous_subtype_val : Continuous (fun x : Fan g => x.val)).subtype_mk
      (fun x => (fanToDisk x).property)

/-- On a boundary triangle the fan parameter increases in the positive
boundary direction. A backwards letter uses the complementary parameter. -/
theorem boundaryEdgeCoordinates (x : Boundary g) (i : Side g)
    (hi : triangle i x.val.val) :
    ∃ t : I, diskFanHomeomorph g x.val = edge i t ∧
      ∀ rev : Bool, edgeParameter i rev x =
        if rev = true then 1 - (t : ℝ) else (t : ℝ) := by
  obtain ⟨he, hl⟩ := diskTriangleCoordinates x.val i hi
  have hc := congrFun he none
  rw [tri_center, x.property] at hc
  have ha := x.val.property.1 (some i)
  have hb := x.val.property.1 (some (nextSide i))
  let t : I := ⟨x.val.val (some (nextSide i)), hb, by linarith⟩
  have ht : x.val.val (some i) = 1 - (t : ℝ) := by
    change x.val.val (some i) = 1 - x.val.val (some (nextSide i))
    linarith
  refine ⟨t, ?_, ?_⟩
  · apply Subtype.ext
    change x.val.val = tri i (1 - (t : ℝ)) (t : ℝ)
    rw [← ht]
    exact he
  · intro rev
    change (if rev = true then x.val.val (some i) else (t : ℝ)) = _
    rw [ht]

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon


namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

private theorem block_lt_genus (hg : 1 ≤ g) (i : Side g) : i.1.val < g := by
  have h : i.1.val < max g 1 := i.1.isLt
  omega

private theorem pairedLetters (hg : 1 ≤ g) (i : Side g) :
    ∃ (e : Edge g .polygon) (a : Bool),
      letter i .polygon = some (e,a) ∧
      letter (pairedSide i) .polygon = some (e,!a) := by
  have hi := block_lt_genus hg i
  have hj := block_lt_genus hg (pairedSide i)
  simp only [letter, dite_eq_left hi, dite_eq_left hj]
  refine ⟨_, _, rfl, ?_⟩
  rcases i with ⟨c,k⟩
  fin_cases k <;> rfl

private theorem matchedLetters (hg : 1 ≤ g) (i j : Side g)
    (e : Edge g .polygon) (a b : Bool)
    (ha : letter i .polygon = some (e,a))
    (hb : letter j .polygon = some (e,b)) :
    (j = i ∧ b = a) ∨ (j = pairedSide i ∧ b = !a) := by
  have hi := block_lt_genus hg i
  have hj := block_lt_genus hg j
  simp only [letter, dite_eq_left hi, dite_eq_left hj] at ha hb
  obtain ⟨he,ha'⟩ := Prod.mk.inj (Option.some.inj ha)
  obtain ⟨hf,hb'⟩ := Prod.mk.inj (Option.some.inj hb)
  subst a
  subst b
  obtain ⟨hc,hk⟩ := Prod.mk.inj (he.trans hf.symm)
  have hblock : i.1 = j.1 :=
    Fin.ext (congrArg (fun z : Fin g => z.val) hc)
  rcases i with ⟨c,k⟩
  rcases j with ⟨d,l⟩
  change c = d at hblock
  subst d
  fin_cases k <;> fin_cases l <;>
    first
    | exact Or.inl ⟨rfl,rfl⟩
    | exact Or.inr ⟨rfl,rfl⟩
    | cases hk

private theorem fanEdgeBoundaryData (x : Boundary g) (i : Side g) (t : I)
    (h : diskFanHomeomorph g x.val = edge i t) :
    triangle i x.val.val ∧
      ∀ rev : Bool, edgeParameter i rev x =
        if rev = true then 1 - (t : ℝ) else (t : ℝ) := by
  have he : x.val.val = tri i (1 - (t : ℝ)) (t : ℝ) :=
    congrArg Subtype.val h
  constructor
  · intro j hj hn
    rw [he]
    simp [tri, hj, hn]
  · intro rev
    unfold edgeParameter
    rw [he, tri_left, tri_right]

private theorem boundarySpokeIff (x : Boundary g) (i : Side g) :
    spoke i x.val.val ↔ diskFanHomeomorph g x.val = edge i 0 := by
  constructor
  · intro hi
    have ht : triangle i x.val.val := fun j hj _ => hi j hj
    obtain ⟨t,he,hp⟩ := boundaryEdgeCoordinates x i ht
    have h0 : t = 0 := by
      apply Subtype.ext
      change (t : ℝ) = 0
      have h : x.val.val (some (nextSide i)) = (t : ℝ) := hp false
      exact h.symm.trans (hi _ (fan_next_ne i))
    rw [h0] at he
    exact he
  · intro h j hj
    have he : x.val.val = (edge i 0).val := congrArg Subtype.val h
    rw [he]
    simp [edge, tri, hj]

/-- The attaching relation in the cellular model agrees with the fan's
reversed-side gluing in positive genus. In genus zero the entire boundary
is identified, as required by the constant attaching map. -/
theorem boundarySeamIff (x y : Boundary g) :
    seam x y ↔ g = 0 ∨
      glued edge (diskFanHomeomorph g x.val) (diskFanHomeomorph g y.val) := by
  by_cases hz : g = 0
  · exact ⟨fun _ => Or.inl hz, fun _ => Or.inl hz⟩
  have hg : 1 ≤ g := by omega
  constructor
  · rintro (h | ⟨⟨i,hi⟩,⟨j,hj⟩⟩ | ⟨i,j,e,a,b,hi,hj,ha,hb,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨i,j,
        (boundarySpokeIff x i).mp hi, (boundarySpokeIff y j).mp hj⟩))
    · obtain ⟨s,hs,ps⟩ := boundaryEdgeCoordinates x i hi
      obtain ⟨t,ht,pt⟩ := boundaryEdgeCoordinates y j hj
      rw [ps a, pt b] at h
      rcases matchedLetters hg i j e a b ha hb with ⟨hji,hba⟩ | ⟨hji,hba⟩
      · subst j
        subst b
        have hst : s = t := by
          apply Subtype.ext
          cases a
          · exact h
          · change 1 - (s : ℝ) = 1 - (t : ℝ) at h
            linarith
        subst t
        exact Or.inr (Or.inl (hs.trans ht.symm))
      · subst j
        subst b
        have hts : t = unitInterval.symm s := by
          apply Subtype.ext
          change (t : ℝ) = 1 - (s : ℝ)
          cases a
          · change (s : ℝ) = 1 - (t : ℝ) at h
            linarith
          · exact h.symm
        rw [hts] at ht
        exact Or.inr (Or.inr (Or.inr ⟨i,s,hs,ht⟩))
  · rintro (h | h | ⟨i,j,hi,hj⟩ | ⟨i,t,hi,hj⟩)
    · exact Or.inl h
    · have hxy : x = y := Subtype.ext ((diskFanHomeomorph g).injective h)
      subst y
      obtain ⟨i,hi⟩ := x.val.property.2.2
      obtain ⟨e,a,ha,_⟩ := pairedLetters hg i
      exact Or.inr (Or.inr ⟨i,i,e,a,a,hi,hi,ha,ha,rfl⟩)
    · exact Or.inr (Or.inl ⟨⟨i,(boundarySpokeIff x i).mpr hi⟩,
        ⟨j,(boundarySpokeIff y j).mpr hj⟩⟩)
    · obtain ⟨e,a,ha,hb⟩ := pairedLetters hg i
      obtain ⟨hxi,px⟩ := fanEdgeBoundaryData x i t hi
      obtain ⟨hyj,py⟩ := fanEdgeBoundaryData y (pairedSide i) (unitInterval.symm t) hj
      refine Or.inr (Or.inr ⟨i,pairedSide i,e,a,!a,hxi,hyj,ha,hb,?_⟩)
      rw [px a, py (!a)]
      cases a
      · change (t : ℝ) = 1 - (1 - (t : ℝ))
        ring
      · rfl

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon


namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

private theorem rimRespects (hg : 1 ≤ g) (x y : Boundary g) (h : seam x y) :
    fanQ (diskFanHomeomorph g x.val) = fanQ (diskFanHomeomorph g y.val) := by
  apply (glued_iff hg edge edge_next edge_inj _ _).mpr
  exact ((boundarySeamIff x y).mp h).resolve_left (by omega)

private def polygonToFan (hg : 1 ≤ g) : Space g .polygon → FanSurface g
  | .rim r => Quot.lift (fun x : Boundary g => fanQ (diskFanHomeomorph g x.val))
      (rimRespects hg) r
  | .face p => fanQ (diskFanHomeomorph g p.val)

private theorem polygonToFan_chart (hg : 1 ≤ g) (x : Disk g) :
    polygonToFan hg (PolygonFace.chart .polygon x) = fanQ (diskFanHomeomorph g x) := by
  unfold PolygonFace.chart
  split <;> rfl

private def edgeBoundary (i : Side g) (t : I) : Boundary g :=
  ⟨fanToDisk (edge i t), by
    change tri i (1 - (t : ℝ)) (t : ℝ) none = 0
    rw [tri_center]
    ring⟩

private theorem boundaryChart (x : Boundary g) :
    PolygonFace.chart .polygon x.val = Space.rim (attach g .polygon x) := by
  unfold PolygonFace.chart
  rw [dite_eq_left x.property]

private theorem fanRespects (x y : Fan g) (h : sideIdentification edge x y) :
    PolygonFace.chart .polygon (fanToDisk x) =
      PolygonFace.chart .polygon (fanToDisk y) := by
  obtain ⟨i,t,u,hu,rfl,rfl⟩ := h
  have he : u = unitInterval.symm t := Subtype.ext hu
  subst u
  let a := edgeBoundary i t
  let b := edgeBoundary (pairedSide i) (unitInterval.symm t)
  change PolygonFace.chart .polygon a.val = PolygonFace.chart .polygon b.val
  rw [boundaryChart a, boundaryChart b]
  apply congrArg (@Space.rim g .polygon)
  have hs : seam a b := (boundarySeamIff a b).mpr
    (Or.inr (Or.inr (Or.inr ⟨i,t,rfl,rfl⟩)))
  exact Quot.sound hs

private def fanToPolygon : FanSurface g → Space g .polygon :=
  Quot.lift (fun x : Fan g => PolygonFace.chart .polygon (fanToDisk x)) fanRespects

/-- The two quotient presentations of the positive-genus polygon agree
on the full characteristic disk, including its oriented boundary. -/
def polygonFanHomeomorph (hg : 1 ≤ g) : Space g .polygon ≃ₜ FanSurface g where
  toFun := polygonToFan hg
  invFun := fanToPolygon
  left_inv y := by
    obtain ⟨x,rfl⟩ := chart_surjective g .polygon y
    rw [polygonToFan_chart]
    rfl
  right_inv y := by
    refine Quot.inductionOn y ?_
    intro x
    exact polygonToFan_chart hg (fanToDisk x)
  continuous_toFun := by
    apply continuous_def.mpr
    intro U hU
    change IsOpen (PolygonFace.chart .polygon ⁻¹' (polygonToFan hg ⁻¹' U))
    have hc : Continuous (fun x : Disk g =>
        polygonToFan hg (PolygonFace.chart .polygon x)) := by
      simp only [polygonToFan_chart]
      exact (show Continuous (fanQ (g := g)) from continuous_quot_mk).comp
        (diskFanHomeomorph g).continuous
    exact hU.preimage hc
  continuous_invFun := by
    exact continuous_quot_lift (fanRespects (g := g))
      ((chart_continuous g .polygon).comp (diskFanHomeomorph g).symm.continuous)

/-- For the polygon in the proof of Li and Sheng, Lemma 3.23, the
cellular vertex corresponds to the vertex of the fan disk chart. -/
theorem polygonFanRealization (hg : 1 ≤ g) :
    ∃ F : Space g .polygon ≃ₜ FanSurface g,
      F (.rim (vertex g)) = fanVertex g ∧
      ∀ x : Disk g, F (PolygonFace.chart .polygon x) =
        fanQ (diskFanHomeomorph g x) := by
  refine ⟨polygonFanHomeomorph hg, ?_, polygonToFan_chart hg⟩
  let i : Side g := (firstBlock g,0)
  have hs : spoke i (corner i).val.val := by
    intro j hj
    simp [corner, basisPoint, hj]
  have he := (boundarySpokeIff (corner i) i).mp hs
  exact congrArg fanQ he

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon


namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/- Li and Sheng, proof of Lemma 3.23, line 1455. The characteristic
   disk gives compactness and radial paths for every genus. In genus
   zero the attaching map collapses the entire boundary to one point. -/

private def radialPoint (x : Disk g) (t : I) : Disk g :=
  ⟨fun k => (1 - (t : ℝ)) * (centre g).val k + (t : ℝ) * x.val k, by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr t.property.2) ((centre g).property.1 k))
        (mul_nonneg t.property.1 (x.property.1 k))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (centre g).property.2.1, x.property.2.1]
      ring
    · obtain ⟨i,hi⟩ := x.property.2.2
      refine ⟨i, ?_⟩
      intro j hj hn
      simp [centre, basisPoint, hi j hj hn]⟩

private theorem radialContinuous (x : Disk g) : Continuous (radialPoint x) := by
  have ht : Continuous (fun t : I => (t : ℝ)) := continuous_subtype_val
  have hc : Continuous (fun t : I => fun k : Node g =>
      (1 - (t : ℝ)) * (centre g).val k + (t : ℝ) * x.val k) := by
    apply continuous_pi
    intro k
    exact ((continuous_const.sub ht).mul continuous_const).add
      (ht.mul continuous_const)
  exact hc.subtype_mk (fun t => (radialPoint x t).property)

private def radialPath (x : Disk g) :
    Path (PolygonFace.chart .polygon (centre g)) (PolygonFace.chart .polygon x) where
  toFun t := PolygonFace.chart .polygon (radialPoint x t)
  continuous_toFun := (chart_continuous g .polygon).comp (radialContinuous x)
  source' := by
    apply congrArg (PolygonFace.chart .polygon)
    apply Subtype.ext
    funext k
    change (1 - (0 : ℝ)) * (centre g).val k + 0 * x.val k = (centre g).val k
    ring
  target' := by
    apply congrArg (PolygonFace.chart .polygon)
    apply Subtype.ext
    funext k
    change (1 - (1 : ℝ)) * (centre g).val k + 1 * x.val k = x.val k
    ring

private theorem polygonCompact (g : ℕ) : CompactSpace (Space g .polygon) := by
  let f : Fan g → Space g .polygon :=
    fun x => PolygonFace.chart .polygon ((diskFanHomeomorph g).symm x)
  have hc : Continuous f :=
    (chart_continuous g .polygon).comp (diskFanHomeomorph g).symm.continuous
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := chart_surjective g .polygon y
    exact ⟨diskFanHomeomorph g x,rfl⟩
  have h := isCompact_range hc
  rw [hs.range_eq] at h
  exact ⟨h⟩

private theorem zeroRim (r : Rim 0 .polygon) : r = vertex 0 := by
  change Quot (@seam 0) at r
  refine Quot.inductionOn r ?_
  intro x
  exact attach_zero x (corner (firstBlock 0,0))

/-- Multiplication by the central coordinate collapses the boundary.
The first coordinate recovers the factor on the open face. -/
private def zeroDiskCode (x : Disk 0) : ℝ × (Node 0 → ℝ) :=
  (x.val none, fun k => x.val none * x.val k)

private def zeroCode : Space 0 .polygon → ℝ × (Node 0 → ℝ)
  | .rim _ => (0,fun _ => 0)
  | .face p => zeroDiskCode p.val

private theorem zeroCode_chart (x : Disk 0) :
    zeroCode (PolygonFace.chart .polygon x) = zeroDiskCode x := by
  unfold PolygonFace.chart
  split
  · rename_i h
    simp [zeroCode, zeroDiskCode, h]
  · rfl

private theorem zeroCode_continuous : Continuous zeroCode := by
  have hc (k : Node 0) : Continuous (fun x : Disk 0 => x.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hd : Continuous zeroDiskCode :=
    (hc none).prodMk (continuous_pi (fun k => (hc none).mul (hc k)))
  apply continuous_def.mpr
  intro U hU
  change IsOpen (PolygonFace.chart .polygon ⁻¹' (zeroCode ⁻¹' U))
  have he : PolygonFace.chart .polygon ⁻¹' (zeroCode ⁻¹' U) = zeroDiskCode ⁻¹' U := by
    ext x
    change zeroCode (PolygonFace.chart .polygon x) ∈ U ↔ zeroDiskCode x ∈ U
    rw [zeroCode_chart]
  rw [he]
  exact hU.preimage hd

private theorem zeroCode_injective : Function.Injective zeroCode := by
  rintro (r | x) (s | y) h
  · exact congrArg (@Space.rim 0 .polygon) ((zeroRim r).trans (zeroRim s).symm)
  · have he : (0 : ℝ) = y.val.val none := congrArg Prod.fst h
    exact (y.property he.symm).elim
  · have he : x.val.val none = 0 := congrArg Prod.fst h
    exact (x.property he).elim
  · have he : x.val.val none = y.val.val none := congrArg Prod.fst h
    apply congrArg (@Space.face 0 .polygon)
    apply Subtype.ext
    apply Subtype.ext
    funext k
    have hk : x.val.val none * x.val.val k = y.val.val none * y.val.val k :=
      congrFun (congrArg Prod.snd h) k
    rw [← he] at hk
    exact mul_left_cancel₀ x.property hk

private theorem separatedByInjection {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hc : Continuous f)
    (hi : Function.Injective f) : T2Space X := by
  rw [t2_iff_isClosed_diagonal]
  have he : Set.diagonal X = (fun p : X × X => (f p.1,f p.2)) ⁻¹' Set.diagonal Y := by
    ext p
    change p.1 = p.2 ↔ f p.1 = f p.2
    exact hi.eq_iff.symm
  rw [he]
  exact isClosed_diagonal.preimage
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

private theorem polygonHausdorff (g : ℕ) : T2Space (Space g .polygon) := by
  by_cases hz : g = 0
  · subst g
    exact separatedByInjection zeroCode zeroCode_continuous zeroCode_injective
  · have hg : 1 ≤ g := by omega
    let _ : T2Space (FanSurface g) := glued_t2 hg edge edge_next edge_inj edge_ct
    exact separatedByInjection (polygonFanHomeomorph hg)
      (polygonFanHomeomorph hg).continuous (polygonFanHomeomorph hg).injective

/-- The one-face polygon realization is compact, Hausdorff and path
connected, including the constant attaching map in genus zero. -/
theorem polygonTopology (g : ℕ) :
    CompactSpace (Space g .polygon) ∧ T2Space (Space g .polygon) ∧
      PathConnectedSpace (Space g .polygon) := by
  refine ⟨polygonCompact g, polygonHausdorff g, ⟨⟨.rim (vertex g)⟩, ?_⟩⟩
  intro x y
  obtain ⟨a,rfl⟩ := chart_surjective g .polygon x
  obtain ⟨b,rfl⟩ := chart_surjective g .polygon y
  exact ⟨(radialPath a).symm.trans (radialPath b)⟩

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace

/- Li and Sheng, proof of Lemma 3.23, line 1455. Restrict the closed
   vertex disk to its open interior and transport the chart to the
   actual cellular polygon, with its unique vertex at the origin. -/

private theorem pullbackOpenDisk {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (F : X ≃ₜ Y) (x : X) (U V : Set Y)
    (ho : IsOpen U) (hu : U ⊆ V)
    (h : ↥V ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (y : ↥V) (hyx : y.val = F x) (hy0 : (h y : ℂ) = 0)
    (him : (fun z : ↥V => (h z : ℂ)) '' {z | z.val ∈ U} =
      Metric.ball (0 : ℂ) 1) :
    ∃ W : Set X, IsOpen W ∧ ∃ hx : x ∈ W,
      ∃ e : ↥W ≃ₜ Metric.ball (0 : ℂ) 1, (e ⟨x,hx⟩ : ℂ) = 0 := by
  have inside (z : ↥V) : z.val ∈ U ↔ (h z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    constructor
    · intro hz
      rw [← him]
      exact ⟨z,hz,rfl⟩
    · intro hz
      rw [← him] at hz
      obtain ⟨w,hw,he⟩ := hz
      have hwz : w = z := h.injective (Subtype.ext he)
      subst w
      exact hw
  let W : Set X := F ⁻¹' U
  have hx : x ∈ W := by
    change F x ∈ U
    rw [← hyx]
    apply (inside y).mpr
    rw [hy0]
    exact Metric.mem_ball_self (by norm_num)
  let f : ↥W → ↥V := fun z => ⟨F z.val, hu z.property⟩
  let j : ↥(Metric.ball (0 : ℂ) 1) → ↥(Metric.closedBall (0 : ℂ) 1) :=
    fun z => ⟨z.val, Metric.ball_subset_closedBall z.property⟩
  let a : ↥W → ↥(Metric.ball (0 : ℂ) 1) :=
    fun z => ⟨(h (f z)).val, (inside (f z)).mp z.property⟩
  let b : ↥(Metric.ball (0 : ℂ) 1) → ↥W := fun z =>
    ⟨F.symm (h.symm (j z)).val, by
      change F (F.symm (h.symm (j z)).val) ∈ U
      rw [F.apply_symm_apply]
      apply (inside _).mpr
      rw [h.apply_symm_apply]
      exact z.property⟩
  have hf : Continuous f := by
    have hc : Continuous (fun z : ↥W => F z.val) :=
      F.continuous.comp continuous_subtype_val
    exact hc.subtype_mk (fun z => (f z).property)
  have hj : Continuous j := by
    have hc : Continuous (fun z : ↥(Metric.ball (0 : ℂ) 1) => z.val) :=
      continuous_subtype_val
    exact hc.subtype_mk (fun z => (j z).property)
  have ha : Continuous a := by
    have hc : Continuous (fun z : ↥W => (h (f z)).val) :=
      continuous_subtype_val.comp (h.continuous.comp hf)
    exact hc.subtype_mk (fun z => (a z).property)
  have hb : Continuous b := by
    have hc : Continuous (fun z : ↥(Metric.ball (0 : ℂ) 1) =>
        F.symm (h.symm (j z)).val) :=
      F.symm.continuous.comp (continuous_subtype_val.comp
        (h.symm.continuous.comp hj))
    exact hc.subtype_mk (fun z => (b z).property)
  have hl : Function.LeftInverse b a := by
    intro z
    apply Subtype.ext
    change F.symm (h.symm (h (f z))).val = z.val
    rw [h.symm_apply_apply]
    exact F.symm_apply_apply z.val
  have hr : Function.RightInverse b a := by
    intro z
    have he : f (b z) = h.symm (j z) := by
      apply Subtype.ext
      exact F.apply_symm_apply (h.symm (j z)).val
    apply Subtype.ext
    change (h (f (b z))).val = z.val
    rw [he, h.apply_symm_apply]
  let e : ↥W ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toFun := a
      invFun := b
      left_inv := hl
      right_inv := hr
      continuous_toFun := ha
      continuous_invFun := hb }
  refine ⟨W, ho.preimage F.continuous, hx, e, ?_⟩
  have he : f ⟨x,hx⟩ = y := Subtype.ext hyx.symm
  change (h (f ⟨x,hx⟩)).val = 0
  rw [he]
  exact hy0

/-- In positive genus the cellular vertex has an open complex disk
neighborhood. The identification sends the prescribed vertex to zero. -/
theorem polygonVertexOpenChart {g : ℕ} (hg : 1 ≤ g) :
    ∃ U : Set (Space g .polygon), IsOpen U ∧
      ∃ hv : Space.rim (vertex g) ∈ U,
        ∃ e : ↥U ≃ₜ Metric.ball (0 : ℂ) 1,
          (e ⟨Space.rim (vertex g),hv⟩ : ℂ) = 0 := by
  obtain ⟨F,hv,_⟩ := polygonFanRealization hg
  obtain ⟨ho,h,⟨y,hy,hy0⟩,_,him⟩ := commutatorVertexDiskChart hg
  refine pullbackOpenDisk F (Space.rim (vertex g))
    (fanQ '' {z : Fan g | 3/4 < peak z})
    (fanQ '' {z : Fan g | 3/4 ≤ peak z}) ho ?_ h y
    (hy.trans hv.symm) hy0 him
  rintro _ ⟨z,hz,rfl⟩
  change (3 : ℝ) / 4 < peak z at hz
  refine ⟨z, ?_, rfl⟩
  change (3 : ℝ) / 4 ≤ peak z
  exact le_of_lt hz

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/- Li and Sheng, proof of Lemma 3.23, line 1455. Parametrize the
   characteristic disk by radial sectors. In genus zero both ends of
   the radial interval collapse, each to its own point. -/

def diskSector (p : Side g × I × I) : Disk g :=
  radialPoint (edgeBoundary p.1 p.2.1).val p.2.2

private theorem diskSectorFormula (i : Side g) (s r : I) :
    (diskSector (i,s,r)).val =
      tri i ((1 - (s : ℝ)) * (r : ℝ)) ((s : ℝ) * (r : ℝ)) := by
  funext k
  change (1 - (r : ℝ)) * (if k = none then (1 : ℝ) else 0) +
    (r : ℝ) * tri i (1 - (s : ℝ)) (s : ℝ) k =
      tri i ((1 - (s : ℝ)) * (r : ℝ)) ((s : ℝ) * (r : ℝ)) k
  unfold tri
  split_ifs <;> ring

theorem diskSectorCenter (i : Side g) (s r : I) :
    (diskSector (i,s,r)).val none = 1 - (r : ℝ) := by
  rw [diskSectorFormula, tri_center]
  ring

theorem diskSectorBoundary (i : Side g) (s r : I) :
    (diskSector (i,s,r)).val none = 0 ↔ r = 1 := by
  rw [diskSectorCenter, sub_eq_zero]
  constructor
  · intro h
    exact Subtype.ext h.symm
  · intro h
    subst r
    rfl

theorem diskSector_continuous (g : ℕ) : Continuous (diskSector (g := g)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  have hr : Continuous (fun p : I × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have he (k : Node g) : Continuous (fun p : I × I => (edge i p.1).val k) :=
    (continuous_apply k).comp
      (continuous_subtype_val.comp ((edge_ct i).comp continuous_fst))
  have hc : Continuous (fun p : I × I => fun k : Node g =>
      (1 - (p.2 : ℝ)) * (centre g).val k + (p.2 : ℝ) * (edge i p.1).val k) := by
    apply continuous_pi
    intro k
    exact ((continuous_const.sub hr).mul continuous_const).add (hr.mul (he k))
  exact hc.subtype_mk (fun p => (diskSector (i,p)).property)

theorem diskSector_surjective (g : ℕ) : Function.Surjective (diskSector (g := g)) := by
  intro x
  obtain ⟨i,hi⟩ := x.property.2.2
  obtain ⟨he,hl⟩ := diskTriangleCoordinates x i hi
  let a := x.val (some i)
  let b := x.val (some (nextSide i))
  have ha : 0 ≤ a := x.property.1 _
  have hb : 0 ≤ b := x.property.1 _
  let r : I := ⟨a + b, add_nonneg ha hb, hl⟩
  obtain ⟨s,hs⟩ : ∃ s : I, (s : ℝ) * (r : ℝ) = b := by
    by_cases hz : a + b = 0
    · refine ⟨0, ?_⟩
      change (0 : ℝ) * (a + b) = b
      rw [zero_mul]
      linarith
    · have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
      let s : I := ⟨b / (a + b), div_nonneg hb hp.le,
        (div_le_iff₀ hp).mpr (by linarith)⟩
      exact ⟨s, div_mul_cancel₀ b hz⟩
  have hs' : (1 - (s : ℝ)) * (r : ℝ) = a := by
    rw [sub_mul, one_mul, hs]
    change a + b - b = a
    ring
  refine ⟨(i,s,r), Subtype.ext ?_⟩
  rw [diskSectorFormula, hs', hs]
  exact he.symm

/-- Away from the centre, equality in the disk is equality of the
radius and of the actual boundary point, including shared corners. -/
theorem diskSectorFiber (i j : Side g) (s t r u : I) :
    diskSector (i,s,r) = diskSector (j,t,u) ↔
      r = u ∧ (r = 0 ∨ edge i s = edge j t) := by
  constructor
  · intro h
    have hc := congrFun (congrArg Subtype.val h) none
    rw [diskSectorCenter, diskSectorCenter] at hc
    have hru : r = u := Subtype.ext (by
      linarith)
    subst u
    refine ⟨rfl, ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have hn : (r : ℝ) ≠ 0 := fun hz => hr (Subtype.ext hz)
    apply Subtype.ext
    funext k
    have hk := congrFun (congrArg Subtype.val h) k
    change (1 - (r : ℝ)) * (centre g).val k + (r : ℝ) * (edge i s).val k =
      (1 - (r : ℝ)) * (centre g).val k + (r : ℝ) * (edge j t).val k at hk
    exact mul_left_cancel₀ hn (add_left_cancel hk)
  · rintro ⟨hru,h⟩
    subst u
    rcases h with hr | he
    · subst r
      apply Subtype.ext
      rw [diskSectorFormula, diskSectorFormula]
      funext k
      simp [tri]
    · change radialPoint (fanToDisk (edge i s)) r = radialPoint (fanToDisk (edge j t)) r
      rw [he]

private theorem zeroChartFiber (x y : Disk 0) :
    PolygonFace.chart .polygon x = PolygonFace.chart .polygon y ↔
      x = y ∨ (x.val none = 0 ∧ y.val none = 0) := by
  constructor
  · intro h
    by_cases hx : x.val none = 0
    · by_cases hy : y.val none = 0
      · exact Or.inr ⟨hx,hy⟩
      · let p : Inside 0 := ⟨y,hy⟩
        exact Or.inl ((chart_eq_face .polygon x p).mp (h.trans (chart_inside .polygon p)))
    · let p : Inside 0 := ⟨x,hx⟩
      exact Or.inl ((chart_eq_face .polygon y p).mp
        (h.symm.trans (chart_inside .polygon p))).symm
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · let a : Boundary 0 := ⟨x,hx⟩
      let b : Boundary 0 := ⟨y,hy⟩
      change PolygonFace.chart .polygon a.val = PolygonFace.chart .polygon b.val
      rw [boundaryChart a, boundaryChart b, attach_zero a b]

/-- The constant attaching map in genus zero collapses the outer
circle as well as the radial parametrization's central circle. -/
theorem zeroPolygonSectorFiber (i j : Side 0) (s t r u : I) :
    PolygonFace.chart .polygon (diskSector (i,s,r)) =
      PolygonFace.chart .polygon (diskSector (j,t,u)) ↔
      r = u ∧ (r = 0 ∨ r = 1 ∨ edge i s = edge j t) := by
  rw [zeroChartFiber, diskSectorFiber, diskSectorBoundary, diskSectorBoundary]
  constructor
  · rintro (⟨hru,hr | he⟩ | ⟨hr,hu⟩)
    · exact ⟨hru,Or.inl hr⟩
    · exact ⟨hru,Or.inr (Or.inr he)⟩
    · exact ⟨hr.trans hu.symm,Or.inr (Or.inl hr)⟩
  · rintro ⟨hru,hr | hr | he⟩
    · exact Or.inl ⟨hru,Or.inl hr⟩
    · exact Or.inr ⟨hr,hru.symm.trans hr⟩
    · exact Or.inl ⟨hru,Or.inr he⟩

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

/- Li and Sheng, proof of Lemma 3.23, line 1455. For the empty word,
   radial reversal interchanges the collapsed boundary and the centre.
   This transports an interior disk chart to the genus-zero vertex. -/

private abbrev ZeroSectors := Side 0 × I × I

private def zeroSectorMap (p : ZeroSectors) : Space 0 .polygon :=
  PolygonFace.chart .polygon (diskSector p)

private def reverseRadius (p : ZeroSectors) : ZeroSectors :=
  (p.1,p.2.1,unitInterval.symm p.2.2)

private theorem reverseRadius_continuous : Continuous reverseRadius := by
  exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd)))

private theorem reverseRadius_twice (p : ZeroSectors) :
    reverseRadius (reverseRadius p) = p := by
  obtain ⟨i,s,r⟩ := p
  have he : unitInterval.symm (unitInterval.symm r) = r := by
    apply Subtype.ext
    change 1 - (1 - (r : ℝ)) = (r : ℝ)
    ring
  change (i,s,unitInterval.symm (unitInterval.symm r)) = (i,s,r)
  rw [he]

private theorem reverseRadius_respects (p q : ZeroSectors)
    (h : zeroSectorMap p = zeroSectorMap q) :
    zeroSectorMap (reverseRadius p) = zeroSectorMap (reverseRadius q) := by
  obtain ⟨i,s,r⟩ := p
  obtain ⟨j,t,u⟩ := q
  obtain ⟨hru,hr⟩ := (zeroPolygonSectorFiber i j s t r u).mp h
  subst u
  apply (zeroPolygonSectorFiber i j s t (unitInterval.symm r)
    (unitInterval.symm r)).mpr
  refine ⟨rfl, ?_⟩
  rcases hr with hr | hr | he
  · subst r
    right
    left
    apply Subtype.ext
    exact sub_zero (1 : ℝ)
  · subst r
    left
    apply Subtype.ext
    exact sub_self (1 : ℝ)
  · exact Or.inr (Or.inr he)

private theorem zeroSectorMap_surjective : Function.Surjective zeroSectorMap := by
  intro y
  obtain ⟨x,rfl⟩ := chart_surjective 0 .polygon y
  obtain ⟨p,rfl⟩ := diskSector_surjective 0 x
  exact ⟨p,rfl⟩

private theorem zeroSectorMap_continuous : Continuous zeroSectorMap :=
  (chart_continuous 0 .polygon).comp (diskSector_continuous 0)

/-- Radial reversal descends to an involutive homeomorphism of the
constant-attachment polygon. Its value at the vertex is the disk centre. -/
theorem zeroPolygonPoleExchange :
    ∃ F : Space 0 .polygon ≃ₜ Space 0 .polygon,
      F (.rim (vertex 0)) = PolygonFace.chart .polygon (centre 0) ∧
      Function.Involutive F ∧
      ∀ (i : Side 0) (s r : I),
        F (PolygonFace.chart .polygon (diskSector (i,s,r))) =
          PolygonFace.chart .polygon (diskSector (i,s,unitInterval.symm r)) := by
  let _ : T2Space (Space 0 .polygon) := polygonHausdorff 0
  let pick : Space 0 .polygon → ZeroSectors :=
    fun y => Classical.choose (zeroSectorMap_surjective y)
  have hpick (y : Space 0 .polygon) : zeroSectorMap (pick y) = y :=
    Classical.choose_spec (zeroSectorMap_surjective y)
  let f : Space 0 .polygon → Space 0 .polygon :=
    fun y => zeroSectorMap (reverseRadius (pick y))
  have hf (p : ZeroSectors) : f (zeroSectorMap p) = zeroSectorMap (reverseRadius p) :=
    reverseRadius_respects (pick (zeroSectorMap p)) p (hpick _)
  have hinv : Function.Involutive f := by
    intro y
    obtain ⟨p,rfl⟩ := zeroSectorMap_surjective y
    exact (congrArg f (hf p)).trans ((hf (reverseRadius p)).trans
      (congrArg zeroSectorMap (reverseRadius_twice p)))
  have hc : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro A hA
    have he : f ⁻¹' A = zeroSectorMap '' ((zeroSectorMap ∘ reverseRadius) ⁻¹' A) := by
      ext y
      constructor
      · intro hy
        exact ⟨pick y,hy,hpick y⟩
      · rintro ⟨p,hp,rfl⟩
        change f (zeroSectorMap p) ∈ A
        rw [hf]
        exact hp
    rw [he]
    exact ((hA.preimage (zeroSectorMap_continuous.comp reverseRadius_continuous)).isCompact.image
      zeroSectorMap_continuous).isClosed
  let F : Space 0 .polygon ≃ₜ Space 0 .polygon :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hc
      continuous_invFun := hc }
  refine ⟨F, ?_, hinv, fun i s r => hf (i,s,r)⟩
  let i : Side 0 := (firstBlock 0,0)
  let b : Boundary 0 := ⟨diskSector (i,0,1), (diskSectorBoundary i 0 1).mpr rfl⟩
  have hv : zeroSectorMap (i,0,1) = Space.rim (vertex 0) := by
    change PolygonFace.chart .polygon b.val = Space.rim (vertex 0)
    rw [boundaryChart b, zeroRim (attach 0 .polygon b)]
  have hz : unitInterval.symm 1 = 0 := Subtype.ext (sub_self (1 : ℝ))
  have hd : diskSector (i,0,0) = centre 0 := by
    apply Subtype.ext
    funext k
    change (1 - (0 : ℝ)) * (centre 0).val k + 0 * (edge i 0).val k =
      (centre 0).val k
    ring
  change f (Space.rim (vertex 0)) = PolygonFace.chart .polygon (centre 0)
  rw [← hv, hf]
  change PolygonFace.chart .polygon (diskSector (i,0,unitInterval.symm 1)) = _
  rw [hz, hd]

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

/- Li and Sheng, proof of Lemma 3.23, line 1455. The characteristic
   disk has its ordinary cyclic boundary order. Relabel the sectors of
   the corner link to recover this order before applying fanDisk.
   The empty attaching word still uses a four-sided characteristic disk. -/

private def sectorSlot (k : Fin 4) : Fin 4 :=
  match k.val with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 1

private def sectorPermutation (g : ℕ) : Side g ≃ Side g where
  toFun i := (i.1,sectorSlot i.2)
  invFun i := (i.1,sectorSlot i.2)
  left_inv := by
    rintro ⟨a,k⟩
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨a,k⟩
    fin_cases k <;> rfl

private theorem sectorOrderExists (g : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ e : Side n ≃ Side g,
      ∀ i, e (cornerStep i) = nextSide (e i) := by
  by_cases hg : g = 0
  · subst g
    refine ⟨1,le_rfl,sectorPermutation 1,?_⟩
    have hb : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
    rintro ⟨a,k⟩
    fin_cases k <;> apply Prod.ext <;> rfl
  · refine ⟨g,by omega,sectorPermutation g,?_⟩
    rintro ⟨a,k⟩
    fin_cases k <;> rfl

private theorem edgeInitialInjective {g : ℕ} {i j : Side g}
    (h : edge i 0 = edge j 0) : i = j := by
  by_contra hne
  have hv := congrFun (congrArg Subtype.val h) (some i)
  change tri i (1 - (0 : ℝ)) 0 (some i) =
    tri j (1 - (0 : ℝ)) 0 (some i) at hv
  simp [tri,hne] at hv

private theorem sectorCornerEquality {n g : ℕ} (e : Side n ≃ Side g)
    (he : ∀ i, e (cornerStep i) = nextSide (e i))
    (i j : Side n) (s t : I) (h : edge (e i) s = edge (e j) t) :
    cornerClass (i,s) = cornerClass (j,t) := by
  have endpoint (a : Side n) (u : I) (hu : u = 0 ∨ u = 1) :
      ∃ b : Side n, edge (e a) u = edge (e b) 0 ∧
        cornerClass (a,u) = cornerClass (b,0) := by
    rcases hu with rfl | rfl
    · exact ⟨a,rfl,rfl⟩
    · refine ⟨cornerStep a,?_,cornerClass_join a⟩
      rw [he,edge_next]
  by_cases hs : s = 0 ∨ s = 1
  · by_cases ht : t = 0 ∨ t = 1
    · obtain ⟨a,ha,hca⟩ := endpoint i s hs
      obtain ⟨b,hb,hcb⟩ := endpoint j t ht
      have hab : a = b := e.injective
        (edgeInitialInjective (ha.symm.trans (h.trans hb)))
      subst b
      exact hca.trans hcb.symm
    · obtain ⟨_,hts⟩ := edge_inj (e j) (e i) t s
        (fun h0 => ht (Or.inl h0)) (fun h1 => ht (Or.inr h1)) h.symm
      subst t
      exact (ht hs).elim
  · obtain ⟨hij,hst⟩ := edge_inj (e i) (e j) s t
      (fun h0 => hs (Or.inl h0)) (fun h1 => hs (Or.inr h1)) h
    have hij' := e.injective hij
    rw [hij',hst]

/-- The characteristic disk in the cellular polygon model is a closed
complex unit disk. Its radial coordinate is the complement of the
central barycentric coordinate, for every genus including zero. -/
theorem characteristicDiskHomeomorph (g : ℕ) :
    ∃ H : Disk g ≃ₜ Metric.closedBall (0 : ℂ) 1,
      ∀ x : Disk g, ‖(H x : ℂ)‖ = 1 - x.val none := by
  obtain ⟨n,hn,e,he⟩ := sectorOrderExists g
  let B : Side n × I × I → Disk g := fun p => diskSector (e p.1,p.2)
  have hc : Continuous B := by
    have ce : Continuous (fun i : Side n => e i) := continuous_of_discreteTopology
    exact (diskSector_continuous g).comp
      ((ce.comp continuous_fst).prodMk continuous_snd)
  have hs : Function.Surjective B := by
    intro x
    obtain ⟨⟨i,s,r⟩,hx⟩ := diskSector_surjective g x
    refine ⟨(e.symm i,s,r),?_⟩
    change diskSector (e (e.symm i),s,r) = x
    rw [e.apply_symm_apply]
    exact hx
  have hj (i : Side n) (r : I) : B (i,1,r) = B (cornerStep i,0,r) := by
    refine (diskSectorFiber (e i) (e (cornerStep i)) 1 0 r r).mpr
      ⟨rfl,Or.inr ?_⟩
    rw [he,edge_next]
  have hz (i j : Side n) (s t : I) : B (i,s,0) = B (j,t,0) := by
    exact (diskSectorFiber (e i) (e j) s t 0 0).mpr ⟨rfl,Or.inl rfl⟩
  have hf (i j : Side n) (s t r u : I) (h : B (i,s,r) = B (j,t,u)) :
      r = u ∧ (r = 0 ∨ cornerClass (i,s) = cornerClass (j,t)) := by
    obtain ⟨hru,hr⟩ := (diskSectorFiber (e i) (e j) s t r u).mp h
    refine ⟨hru,?_⟩
    rcases hr with hr | hed
    · exact Or.inl hr
    · exact Or.inr (sectorCornerEquality e he i j s t hed)
  obtain ⟨H,hH⟩ := fanDisk hn B hc hs hj hz hf
  refine ⟨H,?_⟩
  intro x
  obtain ⟨⟨i,s,r⟩,rfl⟩ := hs x
  rw [hH]
  change (r : ℝ) = 1 - (diskSector (e i,s,r)).val none
  rw [diskSectorCenter]
  ring

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace

/- Li and Sheng, proof of Lemma 3.23, line 1455. Restrict the
   characteristic disk to the open face. For the constant attaching
   map, radial reversal carries this chart to the collapsed boundary. -/

private theorem insideDiskChart (g : ℕ) :
    ∃ D : Inside g ≃ₜ Metric.ball (0 : ℂ) 1,
      ∀ p : Inside g, ‖(D p : ℂ)‖ = 1 - p.val.val none := by
  obtain ⟨H,hH⟩ := characteristicDiskHomeomorph g
  let j : ↥(Metric.ball (0 : ℂ) 1) → ↥(Metric.closedBall (0 : ℂ) 1) :=
    fun z => ⟨z.val, Metric.ball_subset_closedBall z.property⟩
  have hj : Continuous j := by
    have hc : Continuous (fun z : ↥(Metric.ball (0 : ℂ) 1) => z.val) :=
      continuous_subtype_val
    exact hc.subtype_mk (fun z => (j z).property)
  let a : Inside g → ↥(Metric.ball (0 : ℂ) 1) := fun p =>
    ⟨(H p.val).val, by
      rw [Metric.mem_ball, dist_zero_right, hH]
      have hp : 0 < p.val.val none :=
        lt_of_le_of_ne (p.val.property.1 none) (Ne.symm p.property)
      linarith⟩
  let b : ↥(Metric.ball (0 : ℂ) 1) → Inside g := fun z =>
    ⟨H.symm (j z), by
      intro hz
      have h := hH (H.symm (j z))
      rw [H.apply_symm_apply, hz, sub_zero] at h
      have hl := z.property
      rw [Metric.mem_ball, dist_zero_right] at hl
      exact (ne_of_lt hl) h⟩
  have ha : Continuous a := by
    have hc : Continuous (fun p : Inside g => (H p.val).val) :=
      continuous_subtype_val.comp (H.continuous.comp continuous_subtype_val)
    exact hc.subtype_mk (fun p => (a p).property)
  have hb : Continuous b :=
    (H.symm.continuous.comp hj).subtype_mk (fun z => (b z).property)
  have hl : Function.LeftInverse b a := by
    intro p
    apply Subtype.ext
    exact H.symm_apply_apply p.val
  have hr : Function.RightInverse b a := by
    intro z
    apply Subtype.ext
    change (H (H.symm (j z))).val = z.val
    rw [H.apply_symm_apply]
  let D : Inside g ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toFun := a
      invFun := b
      left_inv := hl
      right_inv := hr
      continuous_toFun := ha
      continuous_invFun := hb }
  exact ⟨D, fun p => hH p.val⟩

private theorem transportedFaceChart (g : ℕ)
    (F : Space g .polygon ≃ₜ Space g .polygon) :
    IsOpen (Set.range (fun p : Inside g => F (Space.face p))) ∧
    ∃ e : ↥(Set.range (fun p : Inside g => F (Space.face p))) ≃ₜ
        Metric.ball (0 : ℂ) 1,
      ∀ p : Inside g, ‖(e ⟨F (Space.face p),⟨p,rfl⟩⟩ : ℂ)‖ =
        1 - p.val.val none := by
  obtain ⟨hc,hi,ho⟩ := face_chart g .polygon
  obtain ⟨D,hD⟩ := insideDiskChart g
  let f : Inside g → Space g .polygon := fun p => F (Space.face p)
  have hf : Continuous f := F.continuous.comp hc
  have hinj : Function.Injective f := F.injective.comp hi
  have hopen : IsOpenMap f := F.isOpenMap.comp ho
  let E := Equiv.ofInjective f hinj
  have hE : Continuous E := by
    exact hf.subtype_mk (fun p => (E p).property)
  have hEi : Continuous E.symm := by
    apply continuous_def.mpr
    intro V hV
    have he : E.symm ⁻¹' V =
        (Subtype.val : ↥(Set.range f) → Space g .polygon) ⁻¹' (f '' V) := by
      ext y
      obtain ⟨p,rfl⟩ := E.surjective y
      change E.symm (E p) ∈ V ↔ f p ∈ f '' V
      rw [E.symm_apply_apply]
      constructor
      · intro hp
        exact ⟨p,hp,rfl⟩
      · rintro ⟨q,hq,heq⟩
        exact (hinj heq) ▸ hq
    rw [he]
    exact (hopen V hV).preimage continuous_subtype_val
  let R : Inside g ≃ₜ ↥(Set.range f) :=
    { toEquiv := E
      continuous_toFun := hE
      continuous_invFun := hEi }
  refine ⟨?_, R.symm.trans D, ?_⟩
  · change IsOpen (Set.range f)
    rw [← Set.image_univ]
    exact hopen _ isOpen_univ
  · intro p
    change ‖(D (E.symm (E p)) : ℂ)‖ = 1 - p.val.val none
    rw [E.symm_apply_apply]
    exact hD p

/-- The open cellular face is an open complex unit disk in every genus.
Its radial coordinate agrees with that of the characteristic disk. -/
theorem polygonFaceOpenChart (g : ℕ) :
    IsOpen (Set.range (@Space.face g .polygon)) ∧
    ∃ e : ↥(Set.range (@Space.face g .polygon)) ≃ₜ Metric.ball (0 : ℂ) 1,
      ∀ p : Inside g, ‖(e ⟨Space.face p,⟨p,rfl⟩⟩ : ℂ)‖ =
        1 - p.val.val none := by
  exact transportedFaceChart g (Homeomorph.refl _)

/-- The common vertex has a disk chart centred at zero, also when
there are no edges and the entire boundary is attached to the vertex. -/
theorem polygonVertexChart (g : ℕ) :
    ∃ U : Set (Space g .polygon), IsOpen U ∧
      ∃ hv : Space.rim (vertex g) ∈ U,
        ∃ e : ↥U ≃ₜ Metric.ball (0 : ℂ) 1,
          (e ⟨Space.rim (vertex g),hv⟩ : ℂ) = 0 := by
  by_cases hg : g = 0
  · subst g
    obtain ⟨F,hF,_,_⟩ := zeroPolygonPoleExchange
    obtain ⟨ho,e,he⟩ := transportedFaceChart 0 F.symm
    let c : Inside 0 := ⟨centre 0, by simp [centre,basisPoint]⟩
    have hv : F.symm (Space.face c) = Space.rim (vertex 0) := by
      rw [← chart_inside .polygon c]
      change F.symm (PolygonFace.chart .polygon (centre 0)) = _
      rw [← hF,F.symm_apply_apply]
    let U := Set.range (fun p : Inside 0 => F.symm (Space.face p))
    have hu : Space.rim (vertex 0) ∈ U := ⟨c,hv⟩
    refine ⟨U,ho,hu,e,?_⟩
    have heq : (⟨Space.rim (vertex 0),hu⟩ : ↥U) =
        ⟨F.symm (Space.face c),⟨c,rfl⟩⟩ := Subtype.ext hv.symm
    apply norm_eq_zero.mp
    rw [heq,he]
    simp [c,centre,basisPoint]
  · exact polygonVertexOpenChart (by omega)

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/- Li and Sheng, proof of Lemma 3.23, line 1455. Reparametrize
   opposite sides compatibly and extend along the radial sectors.
   This allows an interior point of an edge to be moved into the
   open vertex chart without changing the attaching identifications. -/

def polygonSector (p : Side g × I × I) : Space g .polygon :=
  PolygonFace.chart .polygon (diskSector p)

private theorem polygonSector_onto (g : ℕ) :
    Function.Surjective (polygonSector (g := g)) := by
  intro y
  obtain ⟨x,rfl⟩ := chart_surjective g .polygon y
  obtain ⟨p,rfl⟩ := diskSector_surjective g x
  exact ⟨p,rfl⟩

private theorem polygonSector_outer (i : Side g) (s : I) :
    polygonSector (i,s,1) = PolygonFace.chart .polygon (fanToDisk (edge i s)) := by
  apply congrArg (PolygonFace.chart .polygon)
  apply Subtype.ext
  rw [diskSectorFormula]
  change tri i ((1 - (s : ℝ)) * 1) ((s : ℝ) * 1) =
    tri i (1 - (s : ℝ)) (s : ℝ)
  rw [mul_one,mul_one]

private theorem polygonSector_outer_eq (hg : 1 ≤ g) (i j : Side g) (s t : I) :
    polygonSector (i,s,1) = polygonSector (j,t,1) ↔
      glued edge (edge i s) (edge j t) := by
  obtain ⟨F,_,hF⟩ := polygonFanRealization hg
  rw [polygonSector_outer,polygonSector_outer,← F.injective.eq_iff,hF,hF]
  exact glued_iff hg edge edge_next edge_inj (edge i s) (edge j t)

private theorem reparamEdgeEq (e : Side g → I ≃ₜ I)
    (h0 : ∀ i, e i 0 = 0) (h1 : ∀ i, e i 1 = 1)
    (i j : Side g) (s t : I) (h : edge i s = edge j t) :
    edge i (e i s) = edge j (e j t) := by
  have fixEnd (k : Side g) (u : I) (hu : u = 0 ∨ u = 1) : e k u = u := by
    rcases hu with rfl | rfl
    · exact h0 k
    · exact h1 k
  by_cases hs : s = 0 ∨ s = 1
  · have ht : t = 0 ∨ t = 1 := by
      by_contra hn
      obtain ⟨_,hts⟩ := edge_inj j i t s
        (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) h.symm
      subst t
      exact hn hs
    rw [fixEnd i s hs,fixEnd j t ht]
    exact h
  · obtain ⟨hij,hst⟩ := edge_inj i j s t
      (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h)) h
    rw [hij,hst]

private theorem reparamGlued (e : Side g → I ≃ₜ I)
    (h0 : ∀ i, e i 0 = 0) (h1 : ∀ i, e i 1 = 1)
    (hrev : ∀ i t, e (pairedSide i) (unitInterval.symm t) =
      unitInterval.symm (e i t))
    (i j : Side g) (s t : I) (h : glued edge (edge i s) (edge j t)) :
    glued edge (edge i (e i s)) (edge j (e j t)) := by
  rcases h with he | ⟨a,b,ha,hb⟩ | ⟨a,u,ha,hb⟩
  · exact Or.inl (reparamEdgeEq e h0 h1 i j s t he)
  · have hua := reparamEdgeEq e h0 h1 i a s 0 ha
    have hub := reparamEdgeEq e h0 h1 j b t 0 hb
    rw [h0 a] at hua
    rw [h0 b] at hub
    exact Or.inr (Or.inl ⟨a,b,hua,hub⟩)
  · have hua := reparamEdgeEq e h0 h1 i a s u ha
    have hub := reparamEdgeEq e h0 h1 j (pairedSide a) t (unitInterval.symm u) hb
    rw [hrev a u] at hub
    exact Or.inr (Or.inr ⟨a,e a u,hua,hub⟩)

private def sectorChange (e : Side g → I ≃ₜ I) (p : Side g × I × I) :
    Side g × I × I := (p.1,e p.1 p.2.1,p.2.2)

private theorem sectorChange_continuous (e : Side g → I ≃ₜ I) :
    Continuous (sectorChange e) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact continuous_const.prodMk
    (((e i).continuous.comp continuous_fst).prodMk continuous_snd)

private theorem sectorChange_respects (e : Side g → I ≃ₜ I)
    (h0 : ∀ i, e i 0 = 0) (h1 : ∀ i, e i 1 = 1)
    (hrev : ∀ i t, e (pairedSide i) (unitInterval.symm t) =
      unitInterval.symm (e i t))
    (p q : Side g × I × I) (h : polygonSector p = polygonSector q) :
    polygonSector (sectorChange e p) = polygonSector (sectorChange e q) := by
  obtain ⟨i,s,r⟩ := p
  obtain ⟨j,t,u⟩ := q
  change polygonSector (i,e i s,r) = polygonSector (j,e j t,u)
  by_cases hr : r = 1
  · subst r
    have hu : u = 1 := by
      by_contra hn
      have hy : (diskSector (j,t,u)).val none ≠ 0 :=
        fun hz => hn ((diskSectorBoundary j t u).mp hz)
      let y : Inside g := ⟨diskSector (j,t,u),hy⟩
      have hd : diskSector (i,s,1) = diskSector (j,t,u) :=
        (chart_eq_face .polygon (diskSector (i,s,1)) y).mp
          (h.trans (chart_inside .polygon y))
      apply hy
      rw [← hd]
      exact (diskSectorBoundary i s 1).mpr rfl
    subst u
    by_cases hz : g = 0
    · subst g
      exact (zeroPolygonSectorFiber i j (e i s) (e j t) 1 1).mpr
        ⟨rfl,Or.inr (Or.inl rfl)⟩
    · have hg : 1 ≤ g := by omega
      apply (polygonSector_outer_eq hg i j (e i s) (e j t)).mpr
      exact reparamGlued e h0 h1 hrev i j s t
        ((polygonSector_outer_eq hg i j s t).mp h)
  · have hx : (diskSector (i,s,r)).val none ≠ 0 :=
      fun hz => hr ((diskSectorBoundary i s r).mp hz)
    let x : Inside g := ⟨diskSector (i,s,r),hx⟩
    have hd : diskSector (i,s,r) = diskSector (j,t,u) :=
      ((chart_eq_face .polygon (diskSector (j,t,u)) x).mp
        (h.symm.trans (chart_inside .polygon x))).symm
    obtain ⟨hru,he⟩ := (diskSectorFiber i j s t r u).mp hd
    apply congrArg (PolygonFace.chart .polygon)
    apply (diskSectorFiber i j (e i s) (e j t) r u).mpr
    refine ⟨hru,?_⟩
    rcases he with hz | he
    · exact Or.inl hz
    · exact Or.inr (reparamEdgeEq e h0 h1 i j s t he)

private theorem sectorChange_descend (e : Side g → I ≃ₜ I)
    (h0 : ∀ i, e i 0 = 0) (h1 : ∀ i, e i 1 = 1)
    (hrev : ∀ i t, e (pairedSide i) (unitInterval.symm t) =
      unitInterval.symm (e i t)) :
    ∃ f : Space g .polygon → Space g .polygon, Continuous f ∧
      ∀ (i : Side g) (s r : I), f (polygonSector (i,s,r)) =
        polygonSector (i,e i s,r) := by
  let _ : T2Space (Space g .polygon) := polygonHausdorff g
  have hc : Continuous (polygonSector (g := g)) :=
    (chart_continuous g .polygon).comp (diskSector_continuous g)
  obtain ⟨pick,hpick⟩ := (polygonSector_onto g).hasRightInverse
  let f : Space g .polygon → Space g .polygon :=
    fun y => polygonSector (sectorChange e (pick y))
  have hf (p : Side g × I × I) :
      f (polygonSector p) = polygonSector (sectorChange e p) :=
    sectorChange_respects e h0 h1 hrev (pick (polygonSector p)) p (hpick _)
  refine ⟨f,?_,fun i s r => hf (i,s,r)⟩
  apply continuous_iff_isClosed.mpr
  intro A hA
  have he : f ⁻¹' A = polygonSector '' ((polygonSector ∘ sectorChange e) ⁻¹' A) := by
    ext y
    constructor
    · intro hy
      exact ⟨pick y,hy,hpick y⟩
    · rintro ⟨p,hp,rfl⟩
      change f (polygonSector p) ∈ A
      rw [hf]
      exact hp
  rw [he]
  exact ((hA.preimage (hc.comp (sectorChange_continuous e))).isCompact.image hc).isClosed

/-- Endpoint-preserving changes of the side parameters which commute
with the reversed pairing induce a homeomorphism of the cellular
polygon. The radial coordinate is unchanged, including in genus zero. -/
theorem polygonSideReparametrization (e : Side g → I ≃ₜ I)
    (h0 : ∀ i, e i 0 = 0) (h1 : ∀ i, e i 1 = 1)
    (hrev : ∀ i t, e (pairedSide i) (unitInterval.symm t) =
      unitInterval.symm (e i t)) :
    ∃ F : Space g .polygon ≃ₜ Space g .polygon,
      ∀ (i : Side g) (s r : I), F (polygonSector (i,s,r)) =
        polygonSector (i,e i s,r) := by
  let d : Side g → I ≃ₜ I := fun i => (e i).symm
  have hd0 (i : Side g) : d i 0 = 0 := by
    apply (e i).injective
    change e i ((e i).symm 0) = e i 0
    rw [Homeomorph.apply_symm_apply,h0]
  have hd1 (i : Side g) : d i 1 = 1 := by
    apply (e i).injective
    change e i ((e i).symm 1) = e i 1
    rw [Homeomorph.apply_symm_apply,h1]
  have hdrev (i : Side g) (t : I) :
      d (pairedSide i) (unitInterval.symm t) = unitInterval.symm (d i t) := by
    apply (e (pairedSide i)).injective
    dsimp only [d]
    rw [Homeomorph.apply_symm_apply,hrev,Homeomorph.apply_symm_apply]
  obtain ⟨f,hfc,hf⟩ := sectorChange_descend e h0 h1 hrev
  obtain ⟨b,hbc,hb⟩ := sectorChange_descend d hd0 hd1 hdrev
  have hl : Function.LeftInverse b f := by
    intro y
    obtain ⟨⟨i,s,r⟩,rfl⟩ := polygonSector_onto g y
    rw [hf,hb]
    change polygonSector (i,(e i).symm (e i s),r) = polygonSector (i,s,r)
    rw [Homeomorph.symm_apply_apply]
  have hr : Function.RightInverse b f := by
    intro y
    obtain ⟨⟨i,s,r⟩,rfl⟩ := polygonSector_onto g y
    rw [hb,hf]
    change polygonSector (i,e i ((e i).symm s),r) = polygonSector (i,s,r)
    rw [Homeomorph.apply_symm_apply]
  let F : Space g .polygon ≃ₜ Space g .polygon :=
    { toFun := f
      invFun := b
      left_inv := hl
      right_inv := hr
      continuous_toFun := hfc
      continuous_invFun := hbc }
  exact ⟨F,hf⟩

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

/- Li and Sheng, proof of Lemma 3.23, line 1455. Positive weights on
   the endpoints give a fractional linear change of side parameter.
   Swapping the weights on the paired side respects the reversed gluing.
   This moves a chosen interior edge point into a vertex neighborhood. -/

private theorem sideDen_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : I) :
    0 < a * (x : ℝ) + b * (1 - (x : ℝ)) := by
  by_cases hx : (x : ℝ) = 0
  · rw [hx, mul_zero, zero_add, sub_zero, mul_one]
    exact hb
  · have hp : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx)
    exact add_pos_of_pos_of_nonneg (mul_pos ha hp)
      (mul_nonneg hb.le (sub_nonneg.mpr x.property.2))

private def sideScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : I) : I :=
  ⟨a * (x : ℝ) / (a * (x : ℝ) + b * (1 - (x : ℝ))), by
    have hd := sideDen_pos ha hb x
    constructor
    · exact div_nonneg (mul_nonneg ha.le x.property.1) hd.le
    · apply (div_le_iff₀ hd).mpr
      rw [one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hb.le (sub_nonneg.mpr x.property.2))⟩

private theorem sideScale_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (sideScale ha hb) := by
  have hx : Continuous (fun x : I => (x : ℝ)) := continuous_subtype_val
  have hn : Continuous (fun x : I => a * (x : ℝ)) := continuous_const.mul hx
  have hd : Continuous (fun x : I => a * (x : ℝ) + b * (1 - (x : ℝ))) :=
    hn.add (continuous_const.mul (continuous_const.sub hx))
  exact (hn.div hd (fun x => (sideDen_pos ha hb x).ne')).subtype_mk
    (fun x => (sideScale ha hb x).property)

private theorem sideScale_inverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.LeftInverse (sideScale hb ha) (sideScale ha hb) := by
  intro x
  let y := sideScale ha hb x
  let D := a * (x : ℝ) + b * (1 - (x : ℝ))
  have hd : 0 < D := sideDen_pos ha hb x
  have hy : (y : ℝ) * D = a * (x : ℝ) :=
    div_mul_cancel₀ _ hd.ne'
  have hc : (1 - (y : ℝ)) * D = b * (1 - (x : ℝ)) := by
    rw [sub_mul, one_mul, hy]
    dsimp only [D]
    ring
  apply Subtype.ext
  change b * (y : ℝ) / (b * (y : ℝ) + a * (1 - (y : ℝ))) = (x : ℝ)
  apply (div_eq_iff (sideDen_pos hb ha y).ne').mpr
  apply mul_right_cancel₀ hd.ne'
  calc
    b * (y : ℝ) * D = b * ((y : ℝ) * D) := mul_assoc _ _ _
    _ = (x : ℝ) * (b * ((y : ℝ) * D) + a * ((1 - (y : ℝ)) * D)) := by
      rw [hy, hc]
      ring
    _ = (x : ℝ) * (b * (y : ℝ) + a * (1 - (y : ℝ))) * D := by ring

private def sideScaleHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : I ≃ₜ I where
  toFun := sideScale ha hb
  invFun := sideScale hb ha
  left_inv := sideScale_inverse ha hb
  right_inv := sideScale_inverse hb ha
  continuous_toFun := sideScale_continuous ha hb
  continuous_invFun := sideScale_continuous hb ha

/-- Any two interior parameters on a specified side are related by a
homeomorphism of the cellular polygon which preserves the radial coordinate
on that sector. The same construction works for the constant attachment. -/
theorem polygonEdgeMotion {g : ℕ} (i : Side g) (s t : I)
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∃ F : Space g .polygon ≃ₜ Space g .polygon,
      ∀ r : I, F (polygonSector (i,s,r)) = polygonSector (i,t,r) := by
  let a := (t : ℝ) * (1 - (s : ℝ))
  let b := (s : ℝ) * (1 - (t : ℝ))
  have ha : 0 < a := mul_pos ht0 (sub_pos.mpr hs1)
  have hb : 0 < b := mul_pos hs0 (sub_pos.mpr ht1)
  have hne : pairedSide i ≠ i := by
    rcases i with ⟨c,k⟩
    intro h
    have hk := congrArg (fun j : Side g => j.2.val) h
    fin_cases k <;> cases hk
  let w : Side g → ℝ := fun j => if j = i then a else b
  have hw (j : Side g) : 0 < w j := by
    dsimp only [w]
    split
    · exact ha
    · exact hb
  let e : Side g → I ≃ₜ I :=
    fun j => sideScaleHomeomorph (hw j) (hw (pairedSide j))
  have h0 (j : Side g) : e j 0 = 0 := by
    apply Subtype.ext
    change w j * 0 / (w j * 0 + w (pairedSide j) * (1 - 0)) = 0
    simp
  have h1 (j : Side g) : e j 1 = 1 := by
    apply Subtype.ext
    change w j * 1 / (w j * 1 + w (pairedSide j) * (1 - 1)) = 1
    rw [mul_one, sub_self, mul_zero, add_zero, div_self (hw j).ne']
  have hrev (j : Side g) (x : I) :
      e (pairedSide j) (unitInterval.symm x) = unitInterval.symm (e j x) := by
    apply Subtype.ext
    change w (pairedSide j) * (1 - (x : ℝ)) /
      (w (pairedSide j) * (1 - (x : ℝ)) +
        w (pairedSide (pairedSide j)) * (1 - (1 - (x : ℝ)))) =
      1 - w j * (x : ℝ) / (w j * (x : ℝ) + w (pairedSide j) * (1 - (x : ℝ)))
    rw [pairedSide_involutive, sub_sub_cancel,
      add_comm (w (pairedSide j) * (1 - (x : ℝ)))]
    have hd := sideDen_pos (hw j) (hw (pairedSide j)) x
    apply (div_eq_iff hd.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hst : e i s = t := by
    apply Subtype.ext
    change w i * (s : ℝ) / (w i * (s : ℝ) + w (pairedSide i) * (1 - (s : ℝ))) =
      (t : ℝ)
    apply (div_eq_iff (sideDen_pos (hw i) (hw (pairedSide i)) s).ne').mpr
    have hwi : w i = a := ite_eq_left rfl
    have hwp : w (pairedSide i) = b := ite_eq_right hne
    rw [hwi, hwp]
    dsimp only [a,b]
    ring
  obtain ⟨F,hF⟩ := polygonSideReparametrization e h0 h1 hrev
  refine ⟨F,?_⟩
  intro r
  rw [hF, hst]

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/- Li and Sheng, proof of Lemma 3.23, line 1455. The vertex chart
   and compatible side reparametrizations supply disk neighborhoods
   along the whole attaching locus. Together with the open face this
   covers the cellular polygon, including the constant attachment. -/

private theorem outerStart (i : Side g) :
    polygonSector (i,0,1) = Space.rim (vertex g) := by
  rw [polygonSector_outer]
  have he : fanToDisk (edge i 0) = (corner i).val := by
    apply Subtype.ext
    funext k
    change tri i (1 - (0 : ℝ)) 0 k = (if k = some i then (1 : ℝ) else 0)
    simp [tri]
  rw [he, boundaryChart (corner i), attach_corner]

private theorem moveOuterInto (i : Side g) (s : I)
    (U : Set (Space g .polygon)) (ho : IsOpen U)
    (hv : Space.rim (vertex g) ∈ U) :
    ∃ F : Space g .polygon ≃ₜ Space g .polygon,
      F (polygonSector (i,s,1)) ∈ U := by
  by_cases hs : s = 0
  · subst s
    refine ⟨Homeomorph.refl _, ?_⟩
    change polygonSector (i,0,1) ∈ U
    rw [outerStart]
    exact hv
  by_cases hs' : s = 1
  · subst s
    refine ⟨Homeomorph.refl _, ?_⟩
    change polygonSector (i,1,1) ∈ U
    rw [polygonSector_outer, edge_next, ← polygonSector_outer, outerStart]
    exact hv
  let f : I → Space g .polygon := fun t => polygonSector (i,t,1)
  have hf : Continuous f := by
    have hc : Continuous (polygonSector (g := g)) :=
      (chart_continuous g .polygon).comp (diskSector_continuous g)
    have hp : Continuous (fun t : I => (i,t,(1 : I))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact hc.comp hp
  have hz : (0 : I) ∈ f ⁻¹' U := by
    change polygonSector (i,0,1) ∈ U
    rw [outerStart]
    exact hv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 hz
  have hm : 0 < min ε 1 := lt_min hε zero_lt_one
  have ht0 : 0 < min ε 1 / 2 := by linarith
  have ht1 : min ε 1 / 2 < 1 := by linarith [min_le_right ε (1 : ℝ)]
  have hte : min ε 1 / 2 < ε := by linarith [min_le_left ε (1 : ℝ)]
  let t : I := ⟨min ε 1 / 2,ht0.le,ht1.le⟩
  have ht : t ∈ Metric.ball (0 : I) ε := by
    rw [Metric.mem_ball]
    change dist (min ε 1 / 2) (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact hte
  have hs0 : 0 < (s : ℝ) :=
    lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
  have hs1 : (s : ℝ) < 1 :=
    lt_of_le_of_ne s.property.2 (fun h => hs' (Subtype.ext h))
  obtain ⟨F,hF⟩ := polygonEdgeMotion i s t hs0 hs1 ht0 ht1
  refine ⟨F,?_⟩
  rw [hF]
  exact hball ht

private def preimageChartEquiv {X : Type} [TopologicalSpace X]
    (F : X ≃ₜ X) (U : Set X) : ↥(F ⁻¹' U) ≃ₜ ↥U where
  toFun z := ⟨F z.val,z.property⟩
  invFun z := ⟨F.symm z.val,by
    change F (F.symm z.val) ∈ U
    rw [F.apply_symm_apply]
    exact z.property⟩
  left_inv z := Subtype.ext (F.symm_apply_apply z.val)
  right_inv z := Subtype.ext (F.apply_symm_apply z.val)
  continuous_toFun := by
    have hc : Continuous (fun z : ↥(F ⁻¹' U) => F z.val) :=
      F.continuous.comp continuous_subtype_val
    exact hc.subtype_mk (fun z => z.property)
  continuous_invFun := by
    have hc : Continuous (fun z : ↥U => F.symm z.val) :=
      F.symm.continuous.comp continuous_subtype_val
    exact hc.subtype_mk (fun z => by
      change F (F.symm z.val) ∈ U
      rw [F.apply_symm_apply]
      exact z.property)

/-- Each point of the cellular polygon has an open neighborhood
homeomorphic to the complex unit disk, for every genus. -/
theorem polygonDiskNeighborhood (x : Space g .polygon) :
    ∃ U : Set (Space g .polygon), IsOpen U ∧ x ∈ U ∧
      Nonempty (↥U ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨⟨i,s,r⟩,rfl⟩ := polygonSector_onto g x
  by_cases hr : r = 1
  · subst r
    obtain ⟨U,ho,hv,e,_⟩ := polygonVertexChart g
    obtain ⟨F,hF⟩ := moveOuterInto i s U ho hv
    exact ⟨F ⁻¹' U,ho.preimage F.continuous,hF,
      ⟨(preimageChartEquiv F U).trans e⟩⟩
  · have hx : (diskSector (i,s,r)).val none ≠ 0 :=
      fun h => hr ((diskSectorBoundary i s r).mp h)
    let p : Inside g := ⟨diskSector (i,s,r),hx⟩
    obtain ⟨ho,e,_⟩ := polygonFaceOpenChart g
    refine ⟨Set.range (@Space.face g .polygon),ho,?_,⟨e⟩⟩
    exact ⟨p,(chart_inside .polygon p).symm⟩

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

/-!
Li and Sheng, proof of Lemma 3.23. Move the base point using an ambient
isotopy. A radial cut-off of a half-turn exchanges two nearby points.
The motion is the identity off a compact disk in a coordinate chart.
-/
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section
open scoped unitInterval _root_.Topology
open Metric Filter

variable {X : Type} [TopologicalSpace X] [T2Space X]

private def cutoff (r d : ℝ) := min 1 (max 0 (2 - 2 * d / r))

private def twist (c : ℂ) (r a : ℝ) (z : ℂ) : ℂ :=
  c + Complex.exp (↑(a * Real.pi * cutoff r ‖z - c‖) * Complex.I) * (z - c)

private theorem twist_continuous (c : ℂ) (r : ℝ) :
    Continuous (fun p : ℝ × ℂ => twist c r p.1 p.2) := by
  unfold twist cutoff
  fun_prop

private theorem twist_norm (c : ℂ) (r a : ℝ) (z : ℂ) :
    ‖twist c r a z - c‖ = ‖z - c‖ := by
  rw [twist, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem twist_cancel (c : ℂ) (r a : ℝ) (z : ℂ) :
    twist c r (-a) (twist c r a z) = z := by
  rw [twist, twist_norm, neg_mul, neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    twist, add_sub_cancel_left, inv_mul_cancel_left₀ (Complex.exp_ne_zero _), add_sub_cancel]

private theorem twist_fixed (c : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ)
    (z : ℂ) (h : r ≤ ‖z-c‖) : twist c r a z = z := by
  have h0 : 2 - 2 * ‖z-c‖ / r ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))
  simp [twist, cutoff, max_eq_left h0]

private theorem twist_half (c : ℂ) {r : ℝ} (hr : 0 < r)
    (z : ℂ) (h : ‖z-c‖ ≤ r/2) : twist c r 1 z = c + c - z := by
  have h1 : 1 ≤ max 0 (2 - 2 * ‖z-c‖ / r) :=
    le_max_of_le_right (by
      have ht : 2 * ‖z-c‖ / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
      linarith)
  rw [twist, cutoff, min_eq_left h1, mul_one, one_mul, Complex.exp_pi_mul_I]
  ring

private def chartTurn (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r a : ℝ) (x : X) : X := by
  classical
  exact if x ∈ e.source then e.symm (twist c r a (e x)) else x

omit [T2Space X] in
private theorem turn_mem (e : OpenPartialHomeomorph X ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall c r ⊆ e.target)
    (a : ℝ) {x : X} (hx : x ∈ e.source) : twist c r a (e x) ∈ e.target := by
  rcases le_total ‖e x - c‖ r with hd | hd
  · apply hsub
    rwa [mem_closedBall, dist_eq_norm, twist_norm]
  · rw [twist_fixed _ hr _ _ hd]
    exact e.map_source hx

private theorem chartTurn_continuous (e : OpenPartialHomeomorph X ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall c r ⊆ e.target) :
    Continuous (fun p : ℝ × X => chartTurn e c r p.1 p.2) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hx : p.2 ∈ e.source
  · have hc : ContinuousAt (fun q : ℝ × X => (q.1, e q.2)) p :=
      continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)
    have ht : ContinuousAt (fun q : ℝ × X => twist c r q.1 (e q.2)) p :=
      ContinuousAt.comp (x := p) (f := fun q : ℝ × X => (q.1,e q.2))
        (g := fun w : ℝ × ℂ => twist c r w.1 w.2) (twist_continuous c r).continuousAt hc
    have hh : ContinuousAt (fun q : ℝ × X => e.symm (twist c r q.1 (e q.2))) p :=
      ContinuousAt.comp (x := p) (f := fun q : ℝ × X => twist c r q.1 (e q.2))
        (g := e.symm) (e.continuousAt_symm (turn_mem e hr hsub p.1 hx)) ht
    apply hh.congr
    filter_upwards [continuous_snd.continuousAt (x := p) (e.open_source.mem_nhds hx)] with q hq
    rw [chartTurn, ite_eq_left (show q.2 ∈ e.source from hq)]
  · let K := e.symm '' closedBall c r
    have hk : IsClosed K := ((isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).isClosed
    have hp : p.2 ∈ Kᶜ := by
      rintro ⟨z,hz,h⟩
      exact hx (h ▸ e.map_target (hsub hz))
    apply (continuous_snd.continuousAt (x := p)).congr
    filter_upwards [continuous_snd.continuousAt (x := p) (hk.isOpen_compl.mem_nhds hp)] with q hq
    unfold chartTurn
    split
    next h =>
        have hd : r ≤ ‖e q.2 - c‖ := by
          by_contra! hn
          exact hq ⟨e q.2, by rw [mem_closedBall, dist_eq_norm]; exact hn.le, e.left_inv h⟩
        rw [twist_fixed _ hr _ _ hd, e.left_inv h]
    next => rfl

omit [T2Space X] in
private theorem chartTurn_bijective (e : OpenPartialHomeomorph X ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall c r ⊆ e.target) (a : ℝ) :
    Function.Bijective (chartTurn e c r a) := by
  classical
  have h (b : ℝ) : Function.LeftInverse (chartTurn e c r (-b)) (chartTurn e c r b) := by
    intro x
    by_cases hx : x ∈ e.source
    · have ht := turn_mem e hr hsub b hx
      simp only [chartTurn, ite_eq_left hx, ite_eq_left (e.map_target ht), e.right_inv ht,
        twist_cancel, e.left_inv hx]
    · simp [chartTurn, hx]
  refine ⟨(h a).injective, ?_⟩
  have hn := h (-a)
  rw [neg_neg] at hn
  exact hn.surjective

/-- A point motion through homeomorphisms, recorded as simultaneous
forward maps. For compact Hausdorff spaces, the given continuous
bijections are homeomorphisms, also jointly in the time parameter. -/
def Moves (x y : X) : Prop :=
  ∃ f : X ≃ₜ X, f x = y ∧
    ∃ H : (ContinuousMap.id X).Homotopy (⟨f, f.continuous⟩ : C(X,X)),
      ∀ t : I, Function.Bijective (fun z : X => H (t,z))

omit [T2Space X] in
private theorem Moves.transitive : IsTrans X (@Moves X _) := by
  constructor
  rintro x y z ⟨f,hf,H,hH⟩ ⟨g,hg,G,hG⟩
  refine ⟨f.trans g, (congrArg g hf).trans hg, G.comp H, fun t => ?_⟩
  exact (hG t).comp (hH t)

private theorem moves_of_turn (e : OpenPartialHomeomorph X ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall c r ⊆ e.target) (x y : X)
    (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hd : ‖e x - c‖ ≤ r/2) (hc : c + c - e x = e y) : Moves x y := by
  classical
  have cont (a : ℝ) : Continuous (chartTurn e c r a) :=
    (chartTurn_continuous e hr hsub).comp (continuous_const.prodMk continuous_id)
  have hi (a : ℝ) : Function.LeftInverse (chartTurn e c r (-a)) (chartTurn e c r a) := by
    intro z
    by_cases hz : z ∈ e.source
    · have ht := turn_mem e hr hsub a hz
      simp only [chartTurn, ite_eq_left hz, ite_eq_left (e.map_target ht), e.right_inv ht,
        twist_cancel, e.left_inv hz]
    · simp [chartTurn, hz]
  have hri := hi (-1)
  rw [neg_neg] at hri
  let f : X ≃ₜ X := ⟨⟨chartTurn e c r 1,chartTurn e c r (-1),hi 1,hri⟩,cont _,cont _⟩
  refine ⟨f, ?_, ⟨⟨fun p => chartTurn e c r p.1.val p.2, ?_⟩, ?_, ?_⟩, ?_⟩
  · change chartTurn e c r 1 x = y
    rw [chartTurn, ite_eq_left hx, twist_half _ hr _ hd, hc, e.left_inv hy]
  · exact (chartTurn_continuous e hr hsub).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro z
    change chartTurn e c r 0 z = z
    by_cases hz : z ∈ e.source <;> simp [chartTurn, hz, twist, e.left_inv]
  · intro z
    rfl
  · exact fun t => chartTurn_bijective e hr hsub t.val

private theorem moves_near (x : X) (e : OpenPartialHomeomorph X ℂ)
    (hx : x ∈ e.source) : ∀ᶠ y in 𝓝 x, Moves x y ∧ Moves y x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  have hr' : 0 < r/2 := half_pos hr
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx)
    (ball_mem_nhds (e x) hr')] with y hy hdist
  let c := (e x + e y)/2
  have hc : ‖e y - e x‖ < r/2 := by
    rw [← dist_eq_norm]
    exact hdist
  have hyc : ‖e y - c‖ ≤ r/2/2 := by
    rw [show e y - c = (e y - e x)/2 by dsimp [c]; ring, norm_div,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith
  have hxc : ‖e x - c‖ ≤ r/2/2 := by
    rw [show e x - c = -(e y - c) by dsimp [c]; ring, norm_neg]
    exact hyc
  have hsub : closedBall c (r/2) ⊆ e.target := by
    intro z hz
    apply hs
    rw [mem_closedBall]
    have hcx : dist c (e x) ≤ r/2/2 := by rw [dist_comm, dist_eq_norm]; exact hxc
    exact (dist_triangle z c (e x)).trans (by linarith [mem_closedBall.mp hz])
  exact ⟨moves_of_turn e hr' hsub x y hx hy hxc (by dsimp [c]; ring),
    moves_of_turn e hr' hsub y x hy hx hyc (by dsimp [c]; ring)⟩

/-- The identity component acts transitively on a connected surface. -/
theorem surfacePointMotion [ConnectedSpace X] [ChartedSpace ℂ X] (x y : X) :
    Moves x y :=
  PreconnectedSpace.induction₂' Moves
    (fun z => moves_near z (chartAt ℂ z) (mem_chart_source ℂ z)) Moves.transitive x y

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
noncomputable section

open CategoryTheory AlgebraicTopology
def integralSingular (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem motion_homology {f g : C(X,Y)} (H : f.Homotopy g) (n : ℕ) :
    (integralSingular n).map (TopCat.ofHom f) =
    (integralSingular n).map (TopCat.ofHom g) := by
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
noncomputable section
open NzLean.HolomorphicConnections.PolygonFace

variable (g : ℕ)

private theorem fanRimLive (F : (Node g → ℝ) → Prop) :
    liveCell .polygon .graph F ↔ liveCell .disk .graph F := by
  have h (x : Disk g) : chart .polygon x ∈ deleted .polygon .graph ↔
      chart .disk x ∈ deleted .disk .graph := by
    simpa only [q_chart] using q_deleted .graph (chart .disk x)
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,fun he => hn ((h x).mpr he)⟩
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,fun he => hn ((h x).mp he)⟩

/-- The integral relative class generates the full relative group.
In particular the connecting map vanishes on every relative two-cycle. -/
theorem allRelativeClasses :
    IntegralGenerator (qRelative g (diskClass g)) ∧
    connecting g = 0 ∧ Function.Bijective (relative g .polygon) := by
  let back := changeRim g .polygon .disk .graph (by intro h; cases h) (fanRimLive g)
  have hinj : Function.Injective back := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : H2 g .disk .graph => z.val) h)
  have gen : IntegralGenerator (qRelative g (diskClass g)) := by
    intro y
    obtain ⟨n,hn,hu⟩ := diskClass_generator g (back y)
    refine ⟨n,hinj ?_,fun k hk => hu k ?_⟩
    · rw [map_zsmul]
      exact hn
    · rw [hk,map_zsmul]
      rfl
  obtain ⟨u,hu,_⟩ := integralClass g
  have hzero : connecting g = 0 := by
    have hz := (pair_exact _).mp ⟨u,hu⟩
    apply AddMonoidHom.ext
    intro y
    obtain ⟨n,hn,_⟩ := gen y
    rw [hn,map_zsmul,hz,smul_zero]
    rfl
  exact ⟨gen,hzero,relative_injective g .polygon,fun y => (pair_exact y).mpr
    (by rw [hzero]; rfl)⟩

/-- Localization at any single interior point is already an isomorphism
on the absolute top cellular homology. Its positive image detects the
global positive face class uniquely. -/
theorem cellularOrientation :
    ∃ u : H2 g .polygon .absolute,
      relative g .polygon u = qRelative g (diskClass g) ∧ IntegralGenerator u ∧
      ∀ p : Inside g, Function.Bijective (localImage p) ∧
        ∀ z, localImage p z = qLocal p (diskOrientation p) ↔ z = u := by
  obtain ⟨u,hu,_,hp⟩ := integralClass g
  obtain ⟨gen,_,hinj,_⟩ := allRelativeClasses g
  have hu' : IntegralGenerator u := by
    intro y
    obtain ⟨n,hn,hm⟩ := gen (relative g .polygon y)
    refine ⟨n,hinj ?_,fun k hk => hm k ?_⟩
    · rw [map_zsmul,hu]
      exact hn
    · rw [hk,map_zsmul,hu]
  refine ⟨u,hu,hu',?_⟩
  intro p
  obtain ⟨he,hg,_⟩ := hp p
  have hi : Function.Injective (localImage p) := by
    intro x y h
    obtain ⟨n,rfl,_⟩ := hu' x
    obtain ⟨m,rfl,_⟩ := hu' y
    rw [map_zsmul,map_zsmul] at h
    have hnm := (hg _).unique rfl h
    rw [hnm]
  refine ⟨⟨hi,?_⟩,fun z => ?_⟩
  · intro y
    obtain ⟨n,hn,_⟩ := hg y
    exact ⟨n • u,(map_zsmul _ _ _).trans hn.symm⟩
  · rw [← he,hi.eq_iff]

private def fanCellIndex : OneCell g .polygon .absolute ≃ Side g ⊕ (Fin g × Bool) where
  toFun
    | .radial i _ => Sum.inl i
    | .outer e _ => Sum.inr e
  invFun
    | Sum.inl i => .radial i ⟨centre g, by simp [spoke,centre,basisPoint], by simp [deleted]⟩
    | Sum.inr e => .outer e rfl
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; cases i <;> rfl

/-- The fan subdivision has two vertices, a spoke and a triangle
per sector, and one outer cell per generator. The alternating count
uses the actual absolute one-cell index of the cellular differential. -/
theorem polygonFanEulerCount :
    (2 : ℤ) - (Nat.card (OneCell g .polygon .absolute) : ℤ) + (Nat.card (Side g) : ℤ) =
      2 - 2 * (g : ℤ) := by
  rw [Nat.card_congr (fanCellIndex g), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod (α := Fin g) (β := Bool), Fintype.card_fin, Fintype.card_bool]
  omega

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
noncomputable section

open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonFace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point-motion by an ambient isotopy induces the identity on
actual singular homology, with integer coefficients in every degree. -/
theorem motion_preserves (x y : X) (m : Moves x y) :
    ∃ f : X ≃ₜ X, f x = y ∧
      (∃ H : (ContinuousMap.id X).Homotopy (⟨f, f.continuous⟩ : C(X,X)),
        ∀ t : I, Function.Bijective (fun z : X => H (t,z))) ∧
      ∀ n, (integralSingular n).map (TopCat.ofHom (⟨f, f.continuous⟩ : C(X,X))) =
        CategoryTheory.CategoryStruct.id ((integralSingular n).obj (TopCat.of X)) := by
  obtain ⟨f,hf,H,hH⟩ := m
  refine ⟨f,hf,⟨H,hH⟩,fun n => ?_⟩
  exact (motion_homology H n).symm.trans ((integralSingular n).map_id (TopCat.of X))

/-- Every unmarked homeomorphism admits a marked representative in
its isotopy class, with the same action on singular homology. -/
theorem markRepresentative [ConnectedSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    (F : X ≃ₜ Y) (x : X) (y : Y) :
    ∃ f : X ≃ₜ Y, f x = y ∧
      (∃ H : (⟨F,F.continuous⟩ : C(X,Y)).Homotopy (⟨f, f.continuous⟩ : C(X,Y)),
        ∀ t : I, Function.Bijective (fun z : X => H (t,z))) ∧
      ∀ n, (integralSingular n).map (TopCat.ofHom (⟨f, f.continuous⟩ : C(X,Y))) =
        (integralSingular n).map (TopCat.ofHom (⟨F,F.continuous⟩ : C(X,Y))) := by
  obtain ⟨g,hg,H,hH⟩ := surfacePointMotion (F x) y
  let K := H.comp (ContinuousMap.Homotopy.refl (⟨F,F.continuous⟩ : C(X,Y)))
  exact ⟨F.trans g, hg, ⟨K, fun t => (hH t).comp F.bijective⟩,
    fun n => (motion_homology K n).symm⟩

variable (g : ℕ)
private theorem polygonCharted : Nonempty (ChartedSpace ℂ (Space g .polygon)) := by
  have he (x : Space g .polygon) :
      ∃ e : OpenPartialHomeomorph (Space g .polygon) ℂ, x ∈ e.source := by
    obtain ⟨U,ho,hx,⟨F⟩⟩ := polygonDiskNeighborhood x
    let _ : Nonempty U := ⟨⟨x,hx⟩⟩
    let _ : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨F ⟨x,hx⟩⟩
    let a := ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → _)
    let b := Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)
    refine ⟨a.symm.trans (F.toOpenPartialHomeomorph.trans b), ?_⟩
    have ha : a.source = Set.univ := by
      exact _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have hb : b.source = Set.univ := by
      exact _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have hx' : x ∈ a.symm.source :=
      a.map_source (show (⟨x,hx⟩ : U) ∈ a.source from ha.symm ▸ Set.mem_univ _)
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, hb]
    exact ⟨hx',Set.mem_univ _,Set.mem_univ _⟩
  choose e he using he
  exact ⟨⟨Set.range e, e, he, fun x => ⟨x,rfl⟩⟩⟩

/-- The standard polygon, including the constant attachment when g = 0,
is a compact connected Hausdorff surface. The last three conclusions
record the alternating cell count, the absolute cellular generator
detected at every interior point and the action of a motion of the
vertex on singular homology. -/
theorem polygonMarkedSurface :
    CompactSpace (Space g .polygon) ∧ T2Space (Space g .polygon) ∧
    PathConnectedSpace (Space g .polygon) ∧ Nonempty (ChartedSpace ℂ (Space g .polygon)) ∧
    ((2 : ℤ) - (Nat.card (OneCell g .polygon .absolute) : ℤ) + (Nat.card (Side g) : ℤ) =
      2 - 2 * (g : ℤ)) ∧
    (∃ u : H2 g .polygon .absolute,
      relative g .polygon u = qRelative g (diskClass g) ∧ IntegralGenerator u ∧
      ∀ p : Inside g, Function.Bijective (localImage p) ∧
        ∀ z, localImage p z = qLocal p (diskOrientation p) ↔ z = u) ∧
    ∀ y : Space g .polygon, ∃ f : Space g .polygon ≃ₜ Space g .polygon,
      f (Space.rim (vertex g)) = y ∧
      (∃ H : (ContinuousMap.id (Space g .polygon)).Homotopy
        (⟨f, f.continuous⟩ : C(Space g .polygon,Space g .polygon)),
        ∀ t : I, Function.Bijective (fun z : Space g .polygon => H (t,z))) ∧
      ∀ n, (integralSingular n).map
        (TopCat.ofHom (⟨f, f.continuous⟩ : C(Space g .polygon,Space g .polygon))) =
        CategoryTheory.CategoryStruct.id ((integralSingular n).obj (TopCat.of (Space g .polygon))) := by
  obtain ⟨hc,ht,hp⟩ := polygonTopology g
  obtain ⟨ha⟩ := polygonCharted g
  refine ⟨hc,ht,hp,⟨ha⟩,polygonFanEulerCount g,cellularOrientation g,fun y => ?_⟩
  exact motion_preserves _ _ (surfacePointMotion (Space.rim (vertex g)) y)

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
