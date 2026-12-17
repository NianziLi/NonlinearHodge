import ComplexFiberBundle.Geometry.PeriodMaps.PeriodProductQuotient
import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedDualPairing

noncomputable section
open Set Filter
open scoped Topology
namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

namespace Variation

/-- The cotangent frame acts by precomposition with the inverse tangent
frame. This definition does not use the polarization. -/
def dualFrame (i : Sheet V) (y : OrbitSpace V.fiber) : Cov k ≃ Cov k :=
  let s := orbitBase V.fiber y
  let T := (V.ch i.id).bb s
  { toFun := fun l => l.comp T.symm.toContinuousLinearMap
    invFun := fun l => l.comp T.toContinuousLinearMap
    left_inv := fun l => by ext v; simp
    right_inv := fun l => by ext v; simp }

def dualChart (i : Sheet V) := liftChart V.torusAtlas V.dualFrame i

/-- The relative cotangent changes are exactly dual to the relative
derivative of the period charts. This identifies the labels of the
dual-chart atlas intrinsically, even at a change of lift. -/
theorem dual_derivative (i j : Sheet V) (z : E × D k) (hz : z ∈ i.e.target)
    (hj : i.e.symm z ∈ j.e.source) (l : Cov k) (v : D k) :
    (V.dualFrame j (i.e.symm z) l)
      (fderiv ℂ (fun u : D k => (j.e (i.e.symm (z.1,u))).2) z.2 v) =
      V.dualFrame i (i.e.symm z) l v := by
  have hd := (V.ch i.id).vertical_change (V.ch j.id) i.chart j.chart hz hj
    ((V.ch i.id).lift_change (V.ch j.id) (V.bHol _ _) i.chart j.chart hz hj)
  rw [hd.fderiv]
  simp [dualFrame]

/-- The map between total spaces over A. The label u lives in F, and
the output acts on the vertical tangent B. -/
def cotangentEquiv : LPoint (OrbitSpace V.fiber) (D k) ≃
    LPoint (OrbitSpace V.fiber) (Cov k) where
  toFun x := ⟨x.base,toCotangent (V.fiber (orbitBase V.fiber x.base)) x.val⟩
  invFun x := ⟨x.base,(toCotangent (V.fiber (orbitBase V.fiber x.base))).symm x.val⟩
  left_inv := fun x => by simp
  right_inv := fun x => by simp

theorem cotangent_formula (x : LPoint (OrbitSpace V.fiber) (D k)) (v : H k) :
    let a := V.fiber (orbitBase V.fiber x.base)
    (V.cotangentEquiv x).base = x.base ∧ (V.cotangentEquiv x).val (a.p v) = a.q v (a.j x.val) :=
  ⟨rfl,toCotangent_p _ _ _⟩

def localForward (i : Sheet V) (z : (E × D k) × D k) : (E × D k) × Cov k :=
  (z.1,toCotangent ((V.ch i.id).loc z.1.1) z.2)

def localBackward (i : Sheet V) (z : (E × D k) × Cov k) : (E × D k) × D k :=
  (z.1,(toCotangent ((V.ch i.id).loc z.1.1)).symm z.2)

theorem forward_hol (i : Sheet V) {z : (E × D k) × D k} (hz : z.1 ∈ i.e.target) :
    DifferentiableAt ℂ (V.localForward i) z := by
  have h₁ := ((V.ch i.id).target_iff z.1).mp (i.chart.1 hz)
  have hp : DifferentiableAt ℂ
      (fun w : (E × D k) × D k => (w.1.1,w.2)) z :=
    differentiableAt_fst.fst.prodMk differentiableAt_snd
  have hd := ((V.ch i.id).cotangent_hol h₁ z.2).comp z hp
  exact differentiableAt_fst.prodMk hd

theorem backward_hol (i : Sheet V) {z : (E × D k) × Cov k} (hz : z.1 ∈ i.e.target) :
    DifferentiableAt ℂ (V.localBackward i) z := by
  have h₁ := ((V.ch i.id).target_iff z.1).mp (i.chart.1 hz)
  have hp : DifferentiableAt ℂ
      (fun w : (E × D k) × Cov k => (w.1.1,w.2)) z :=
    differentiableAt_fst.fst.prodMk differentiableAt_snd
  have hd := ((V.ch i.id).cotangent_inverse_hol h₁ z.2).comp z hp
  exact differentiableAt_fst.prodMk hd

theorem forward_expr (i : Sheet V) (x : LPoint (OrbitSpace V.fiber) (D k))
    (hx : x.base ∈ i.e.source) :
    V.dualChart i (V.cotangentEquiv x) = V.localForward i (V.productAtlas.chart i x) := by
  let c := V.ch i.id
  let s := orbitBase V.fiber x.base
  have hs : s ∈ c.base.source := c.base_of_source i.chart hx
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro b
  change toCotangent (V.fiber s) x.val ((c.bb s).symm b) =
    toCotangent (c.loc (i.e x.base).1) (c.ff s x.val) b
  rw [c.base_eq i.chart hx,← c.cotangent_coord s hs x.val ((c.bb s).symm b),
    ContinuousLinearEquiv.apply_symm_apply]

theorem backward_expr (i : Sheet V) (x : LPoint (OrbitSpace V.fiber) (Cov k))
    (hx : x.base ∈ i.e.source) :
    V.productAtlas.chart i (V.cotangentEquiv.symm x) =
      V.localBackward i (V.dualChart i x) := by
  have he := V.forward_expr i (V.cotangentEquiv.symm x) hx
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  simp [localForward,localBackward]

theorem backward_on_chart (i : Sheet V) (w : (E × D k) × Cov k)
    (hw : w.1 ∈ i.e.target) :
    V.cotangentEquiv.symm ((V.dualChart i).symm w) =
      (V.productAtlas.chart i).symm (V.localBackward i w) := by
  have he := V.backward_expr i ((V.dualChart i).symm w) (i.e.map_target hw)
  rw [(V.dualChart i).right_inv hw] at he
  rw [← he,(V.productAtlas.chart i).left_inv (i.e.map_target hw)]

theorem change_dual_hol (i j : Sheet V) (z : (E × D k) × Cov k) (hz : z.1 ∈ i.e.target)
    (hj : i.e.symm z.1 ∈ j.e.source) :
    DifferentiableAt ℂ (fun w => V.dualChart j ((V.dualChart i).symm w)) z := by
  let g := fun w => V.productAtlas.chart j ((V.productAtlas.chart i).symm w)
  have hg : DifferentiableAt ℂ g (V.localBackward i z) :=
    V.productAtlas.hol i j _ hz hj
  have h := (V.forward_hol j (z := g (V.localBackward i z)) (j.e.map_source hj)).comp z
    (hg.comp z (V.backward_hol i hz))
  apply h.congr_of_eventuallyEq
  have hn : ∀ᶠ w in 𝓝 z, w.1 ∈ (i.e.symm.trans j.e).source :=
    continuous_fst.continuousAt.eventually_mem
      ((i.e.symm.trans j.e).open_source.mem_nhds ⟨hz,hj⟩)
  filter_upwards [hn] with w hw
  change V.dualChart j ((V.dualChart i).symm w) =
    V.localForward j (V.productAtlas.chart j ((V.productAtlas.chart i).symm (V.localBackward i w)))
  rw [← V.backward_on_chart i w hw.1,← V.forward_expr j (V.cotangentEquiv.symm ((V.dualChart i).symm w)) hw.2,Equiv.apply_symm_apply]

/-- The relative cotangent bundle given by vertical chart differentials. -/
def cotangentAtlas : HAtlas (LPoint (OrbitSpace V.fiber) (Cov k))
    ((E × D k) × Cov k) (Sheet V) :=
  liftedAtlas V.torusAtlas V.dualFrame
    (fun i j z hz hj v => (V.change_dual_hol i j (z,v) hz hj).snd)

theorem cotangent_hol : V.productAtlas.Hol V.cotangentAtlas V.cotangentEquiv := by
  apply HAtlas.hol_of_local
  intro x
  obtain ⟨i,hi⟩ := V.sheetCover x.base
  refine ⟨i,i,hi,hi,?_,?_⟩
  · filter_upwards [(V.productAtlas.target_open i).eventually_mem
      ((V.productAtlas.chart i).map_source hi)] with z hz
    exact i.e.map_target hz
  · apply (V.forward_hol i (z := V.productAtlas.chart i x)
      (i.e.map_source hi)).congr_of_eventuallyEq
    filter_upwards [(V.productAtlas.target_open i).eventually_mem
      ((V.productAtlas.chart i).map_source hi)] with z hz
    exact (V.forward_expr i _ (i.e.map_target hz)).trans
      (congrArg (V.localForward i) ((V.productAtlas.chart i).right_inv hz))

theorem cotangent_inverse_hol : V.cotangentAtlas.Hol V.productAtlas V.cotangentEquiv.symm := by
  apply HAtlas.hol_of_local
  intro x
  obtain ⟨i,hi⟩ := V.sheetCover x.base
  refine ⟨i,i,hi,hi,?_,?_⟩
  · filter_upwards [(V.cotangentAtlas.target_open i).eventually_mem
      ((V.cotangentAtlas.chart i).map_source hi)] with z hz
    exact i.e.map_target hz
  · apply (V.backward_hol i (z := V.cotangentAtlas.chart i x)
      (i.e.map_source hi)).congr_of_eventuallyEq
    filter_upwards [(V.cotangentAtlas.target_open i).eventually_mem
      ((V.cotangentAtlas.chart i).map_source hi)] with z hz
    exact (V.backward_expr i _ (i.e.map_target hz)).trans
      (congrArg (V.localBackward i) ((V.cotangentAtlas.chart i).right_inv hz))

/-- Polarized cotangent description using vertical differentials of
the actual charts of B/p(Vℤ) and the quotient topology on (F ⊕ B)/p(Vℤ). -/
theorem periodCotangent :
    (∀ s, Function.Injective (fun m : ZVec k => (V.fiber s).p (integerIn k m)) ∧
      (∀ b, b ∈ periodGroup (V.fiber s) ↔
        ∃ m : ZVec k, (V.fiber s).p (integerIn k m) = b) ∧
      DiscreteTopology ↥(periodGroup (V.fiber s)) ∧
      Submodule.span ℝ (periodGroup (V.fiber s) : Set (D k)) = ⊤ ∧
      CompactSpace (D k ⧸ periodGroup (V.fiber s))) ∧
    (∀ x y, V.sumOrbit x = V.sumOrbit y ↔
      ∃ m : ZVec k, y = ⟨shift V.fiber m x.base,x.val⟩) ∧
    (∀ x, V.productEquiv (V.sumOrbit x) = ⟨orbitMap V.fiber x.base,x.val⟩) ∧
    V.quotientAtlas.topology = V.orbitSumTopology ∧
    (∀ (i : Sheet V) z, z ∈ (V.quotientAtlas.chart i).target →
      z ∈ (V.sumAtlas.chart i.id).target ∧
      (V.quotientAtlas.chart i).symm z = V.sumOrbit ((V.sumAtlas.chart i.id).symm z)) ∧
    V.quotientAtlas.Hol V.productAtlas V.productEquiv ∧
    V.productAtlas.Hol V.quotientAtlas V.productEquiv.symm ∧
    V.productAtlas.Hol V.cotangentAtlas V.cotangentEquiv ∧
    V.cotangentAtlas.Hol V.productAtlas V.cotangentEquiv.symm ∧
    (∀ (i j : Sheet V) (z : E × D k), z ∈ i.e.target → i.e.symm z ∈ j.e.source →
      ∀ (l : Cov k) (v : D k), (V.dualFrame j (i.e.symm z) l)
        (fderiv ℂ (fun u : D k => (j.e (i.e.symm (z.1,u))).2) z.2 v) =
        V.dualFrame i (i.e.symm z) l v) ∧
    (∀ (x : LPoint (OrbitSpace V.fiber) (D k)) (v : H k),
      let a := V.fiber (orbitBase V.fiber x.base)
      (V.cotangentEquiv x).base = x.base ∧ (V.cotangentEquiv x).val (a.p v) = a.q v (a.j x.val)) :=
  ⟨fun s => fullPeriodLattice (V.fiber s),V.sumOrbit_eq,V.productEquiv_apply,
    V.quotientAtlas_topology,V.quotient_inverse,V.product_bihol.1,V.product_bihol.2,
    V.cotangent_hol,V.cotangent_inverse_hol,V.dual_derivative,V.cotangent_formula⟩

end Variation

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
