import ComplexFiberBundle.Geometry.WeilCriterion.WeilActionModel
noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry
open CoverDolbeault AdaptedFrames FlatCharts
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open NzLean.HolomorphicConnections.AssociatedLiftChartChange
namespace NonlinearHodge.PaperGeometry.Weil.Associated
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local notation "I(" V ")" => 𝓘(ℂ, V)
variable {B G Y Total : ComplexManifold.{0}} [Group G.carrier]
    [MulAction G.carrier Y.carrier] [ChartedSpace ℂ B.carrier]
    {κ X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {f : X → B.carrier} {U : OpenCover X (κ × Y.carrier)}
    {k : Atlas (E := E) (B := ℂ) f U Y.model}
    {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G.carrier}
    {change : κ → κ → B.carrier → ℂ →L[ℂ] ℂ}
    {e : Remak.CurveFrames O change}

/-- The associated bundle described by actual product trivializations.
Each trivialization is written in all preferred charts of the fiber.
The comparison with the structure group is an equality of maps.
No derivatives or extension properties of sections are required here. -/
structure ProductAtlas (k : Atlas (E := E) (B := ℂ) f U Y.model)
    (e : Remak.CurveFrames O change) (g : κ → κ → B.carrier → G.carrier) where
  read : κ → X → Y.carrier
  paste : κ → B.carrier → Y.carrier → X
  over (i s y) : s ∈ O i → f (paste i s y) = s
  right (i s y) : s ∈ O i → read i (paste i s y) = y
  left (i x) : f x ∈ O i → paste i (f x) (read i x) = x
  domain (i c x) : x ∈ U.U (i,c) ↔ f x ∈ O i ∧ read i x ∈ (frame Y c).source
  base (i c) : k.base (i,c) = e.chart i
  second (i c x) : x ∈ U.U (i,c) → (k.chart (i,c) x).2 = frame Y c (read i x)
  transition (i j x) : f x ∈ O i → f x ∈ O j → read j x = g i j (f x) • read i x

namespace ProductAtlas
variable (D : ProductAtlas k e g) {i j : κ} {c d y : Y.carrier} {x : X} {s : B.carrier}

theorem contains (hi : s ∈ O i) (hc : y ∈ (frame Y c).source) :
    D.paste i s y ∈ U.U (i,c) := by
  rw [D.domain,D.over i s y hi,D.right i s y hi]
  exact ⟨hi,hc⟩

theorem chart_point (hi : s ∈ O i) (hc : y ∈ (frame Y c).source) :
    k.chart (i,c) (D.paste i s y) = (e.chart i s,frame Y c y) := by
  have h := D.contains hi hc
  apply Prod.ext
  · exact (k.adapted (i,c) ⟨_,h⟩).trans (by simp only [D.base,D.over i s y hi])
  · rw [D.second i c _ h, D.right i s y hi]

theorem pasteHol {V W : Type} [TopologicalSpace V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [ChartedSpace W V] {z : V} {u : V → B.carrier} {v : V → Y.carrier}
    (hu : MDifferentiableAt I(W) IC u z) (hv : MDifferentiableAt I(W) J(Y) v z)
    (hi : u z ∈ O i) :
    MDifferentiableAt I(W) I(E) (fun a => D.paste i (u a) (v a)) z := by
  let c := v z
  have hc : v z ∈ (frame Y c).source := here Y c
  have hm := ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)).comp z hu
  have hn := (frameHol hc).comp z hv
  have hp := (mdifferentiableAt_prod_module_iff
    (I := I(W)) (x := z) (fun a => (e.chart i (u a),frame Y c (v a)))).mpr ⟨hm,hn⟩
  have h := k.inverseHol_of_atlas (i,c) ⟨_,D.contains hi hc⟩
  change MDifferentiableAt _ _ _ (k.chart (i,c) (D.paste i (u z) (v z))) at h
  rw [D.chart_point hi hc] at h
  apply (h.comp z hp).congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.preimage_mem_nhds ((O i).isOpen.mem_nhds hi),
    hv.continuousAt.preimage_mem_nhds ((frame Y c).open_source.mem_nhds hc)] with a ha ha'
  change D.paste i (u a) (v a) = (k.chart (i,c)).symm (e.chart i (u a),frame Y c (v a))
  rw [← D.chart_point ha ha']
  exact ((k.chart (i,c)).left_inv (by rw [k.source]; exact D.contains ha ha')).symm

theorem readHol (hi : f x ∈ O i) : MDifferentiableAt I(E) J(Y) (D.read i) x := by
  let c := D.read i x
  have hx := (D.domain i c x).mpr ⟨hi,here Y c⟩
  have h := (k.total_derivative (i,c) ⟨x,hx⟩).mdifferentiableAt
  have hh : MDifferentiableAt I(E) J(Y) (Prod.snd ∘ k.chart (i,c)) x :=
    mdifferentiableAt_snd.comp x h
  have hb : (k.chart (i,c) x).2 ∈ (frame Y c).target := by
    rw [D.second i c x hx]
    exact (frame Y c).map_source (here Y c)
  apply ((backHol hb).comp x hh).congr_of_eventuallyEq
  filter_upwards [(U.U (i,c)).isOpen.mem_nhds hx] with t ht
  simp only [Function.comp_apply,D.second i c t ht,back]
  exact ((frame Y c).left_inv ((D.domain i c t).mp ht).2).symm

theorem vertical (hx : x ∈ U.U (i,c)) (v : E) :
    (k.totalD (i,c) ⟨x,hx⟩ v).2 =
      td J(Y) J(Y) (frame Y c) (D.read i x) (td I(E) J(Y) (D.read i) x v) := by
  obtain ⟨hi,hc⟩ := (D.domain i c x).mp hx
  have h : Prod.snd ∘ k.chart (i,c) =ᶠ[𝓝 x] frame Y c ∘ D.read i := by
    filter_upwards [(U.U (i,c)).isOpen.mem_nhds hx] with t ht
    exact D.second i c t ht
  have he := h.mfderiv_eq (I := I(E)) (I' := J(Y))
  rw [mfderiv_comp x (I' := (IC).prod J(Y)) mdifferentiableAt_snd
      (k.total_derivative (i,c) ⟨x,hx⟩).mdifferentiableAt,
      mfderiv_snd, (k.total_derivative (i,c) ⟨x,hx⟩).mfderiv,
      mfderiv_comp x (frameHol hc) (D.readHol hi)] at he
  exact congrArg (fun L : E →L[ℂ] Y.model => L v) he

theorem frameInj (hc : y ∈ (frame Y c).source) :
    Function.Injective (td J(Y) J(Y) (frame Y c) y) := by
  have h : back Y c ∘ frame Y c =ᶠ[𝓝 y] id := by
    filter_upwards [(frame Y c).open_source.mem_nhds hc] with z hz
    exact (frame Y c).left_inv hz
  have l : Function.LeftInverse (td J(Y) J(Y) (back Y c) (frame Y c y))
      (td J(Y) J(Y) (frame Y c) y) := by
    intro v
    rw [← td_comp (frameHol hc) (backHol ((frame Y c).map_source hc)),td_congr _ _ h,td_id]
  exact l.injective

theorem read_inverse (hx : x ∈ U.U (i,c)) (v : ℂ) (w : Y.model) :
    td I(E) J(Y) (D.read i) x ((k.totalD (i,c) ⟨x,hx⟩).symm
      (v,td J(Y) J(Y) (frame Y c) (D.read i x) w)) = w := by
  apply frameInj ((D.domain i c x).mp hx).2
  rw [← D.vertical hx, ContinuousLinearEquiv.apply_symm_apply]

include D in
theorem base_derivative (hx : x ∈ U.U (i,c)) (v : ℂ) :
    k.baseD (i,c) ⟨x,hx⟩ v = td IC IC (e.chart i) (f x) v := by
  have he := (k.base_derivative (i,c) ⟨x,hx⟩).mfderiv
  rw [D.base] at he
  exact congrArg (fun L : ℂ →L[ℂ] ℂ => L v) he.symm

include D in
theorem base_inverse (hx : x ∈ U.U (i,c)) (v : ℂ) :
    (k.baseD (i,c) ⟨x,hx⟩).symm v = td IC IC (e.chart i).symm (e.chart i (f x)) v := by
  have hi := (D.domain i c x).mp hx |>.1
  have hm := (e.chart i).map_source (e.mem hi)
  have hn := (e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds hm)
  have hh : MDifferentiableAt IC IC (e.chart i) ((e.chart i).symm (e.chart i (f x))) := by
    rw [(e.chart i).left_inv (e.mem hi)]
    exact (e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)
  have he : e.chart i ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i (f x))] id := by
    filter_upwards [(e.chart i).open_target.mem_nhds hm] with z hz
    exact (e.chart i).right_inv hz
  have h := td_comp hn hh v
  rw [td_congr _ _ he,td_id,(e.chart i).left_inv (e.mem hi)] at h
  apply (k.baseD (i,c) ⟨x,hx⟩).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,D.base_derivative hx]
  exact h

include D in
theorem base_change (hi : x ∈ U.U (i,c)) (hj : x ∈ U.U (j,d)) (v : ℂ) :
    k.baseD (j,d) ⟨x,hj⟩ ((k.baseD (i,c) ⟨x,hi⟩).symm v) = change i j (f x) v := by
  have a := ((D.domain i c x).mp hi).1
  have b := ((D.domain j d x).mp hj).1
  rw [D.base_derivative hj,D.base_inverse hi,e.change i j (f x) a b]
  exact (e.D_eq_mfderiv a ((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds b)) v).symm

include D in
theorem base_projection (hi : x ∈ U.U (i,c)) (v : ℂ) (w : Y.model) :
    td I(E) IC f x ((k.totalD (i,c) ⟨x,hi⟩).symm (v,w)) =
      td IC IC (e.chart i).symm (e.chart i (f x)) v := by
  rw [← D.base_inverse hi]
  apply (k.baseD (i,c) ⟨x,hi⟩).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (k.base_block (i,c) ⟨x,hi⟩ _).symm.trans
    (congrArg Prod.fst ((k.totalD (i,c) ⟨x,hi⟩).apply_symm_apply (v,w)))

end ProductAtlas
end NonlinearHodge.PaperGeometry.Weil.Associated
