import NonlinearBKNMorphism.Geometry.Correspondence.NormalizedSection
import NonlinearBKNMorphism.Geometry.Products.Comoment
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The projective conic in Example 5.29

We use the quotient topology on Mathlib's projective plane. Normalizing
a nonzero coordinate gives its complex charts. The Veronese map from
the two-chart projective line is a closed holomorphic embedding and its
image is exactly the homogeneous quadratic locus. Its manifold derivative
recovers the Plücker tangent and metric in both charts.
-/

noncomputable section
open scoped LinearAlgebra.Projectivization Manifold Topology ComplexConjugate
open Set Filter Topology Projectivization MeasureTheory

namespace NonlinearBKNMorphism.Subexamples.Conic.Projective

open DegreeChange OnePoint

abbrev Plane := ℙ ℂ (Fin 3 → ℂ)
abbrev Rep := Fin 3 → ℂ
abbrev Patch := ℂ × ℂ
abbrev Order := Equiv.Perm (Fin 3)

def lift (i : Order) (z : Patch) : Rep :=
  fun k ↦ ![(1 : ℂ), z.1, z.2] (i.symm k)

@[simp] theorem lift₀ (i : Order) (z : Patch) : lift i z (i 0) = 1 := by simp [lift]
@[simp] theorem lift₁ (i : Order) (z : Patch) : lift i z (i 1) = z.1 := by simp [lift]
@[simp] theorem lift₂ (i : Order) (z : Patch) : lift i z (i 2) = z.2 := by simp [lift]

theorem lift_ne (i : Order) (z : Patch) : lift i z ≠ 0 := by
  intro he
  have h := congrFun he (i 0)
  simp at h

def point (i : Order) (z : Patch) : Plane := Projectivization.mk ℂ (lift i z) (lift_ne i z)

def patch (i : Order) : Set Plane := {p | p.rep (i 0) ≠ 0}

def ratio (i : Order) (w : Rep) : Patch := (w (i 1) / w (i 0), w (i 2) / w (i 0))
def coord (i : Order) (p : Plane) := ratio i p.rep

theorem mk_mem (i : Order) (v : Rep) (h : v ≠ 0) :
    Projectivization.mk ℂ v h ∈ patch i ↔ v (i 0) ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h
  change (Projectivization.mk ℂ v h).rep (i 0) ≠ 0 ↔ _
  rw [← ha]
  simp [Units.smul_def]

theorem coord_mk (i : Order) (v : Rep) (h : v ≠ 0) :
    coord i (Projectivization.mk ℂ v h) = ratio i v := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h
  unfold coord
  rw [← ha]
  simp [ratio,Units.smul_def,mul_div_mul_left]

@[simp] theorem coord_point (i : Order) (z : Patch) : coord i (point i z) = z := by
  rw [point, coord_mk]
  simp [ratio]

@[simp] theorem point_mem (i : Order) (z : Patch) : point i z ∈ patch i := by
  rw [point,mk_mem]
  simp

theorem point_coord (i : Order) (p : Plane) (hp : p ∈ patch i) :
    point i (coord i p) = p := by
  have hn : p.rep (i 0) ≠ 0 := hp
  apply Eq.trans _ (mk_rep p)
  rw [point,Projectivization.mk_eq_mk_iff']
  refine ⟨(p.rep (i 0))⁻¹, ?_⟩
  ext k
  obtain ⟨k,rfl⟩ := i.surjective k
  fin_cases k <;> simp [lift, coord, ratio, hn, div_eq_mul_inv] <;> ring

theorem lift_smooth (i : Order) (k : Fin 3) : ContDiff ℂ 1 (fun z ↦ lift i z k) := by
  unfold lift
  generalize (i.symm k) = j
  fin_cases j <;> simp <;> fun_prop

theorem point_continuous (i : Order) : Continuous (point i) :=
  continuous_mk (continuous_pi fun k ↦ (lift_smooth i k).continuous) (lift_ne i)

theorem patch_open (i : Order) : IsOpen (patch i) := by
  have h : Projectivization.mk' ℂ ⁻¹' patch i =
      {w : {v : Rep // v ≠ 0} | w.val (i 0) ≠ 0} := by
    ext w
    exact mk_mem i _ _
  rw [← image_preimage_eq (patch i) (Projectivization.isQuotientMap_mk' (K := ℂ)).surjective, h]
  apply Projectivization.isOpenMap_mk'
  exact isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

theorem coord_continuous (i : Order) (p : Plane) (hp : p ∈ patch i) :
    ContinuousAt (coord i) p := by
  let v : {w : Rep // w ≠ 0} := ⟨p.rep,p.rep_ne_zero⟩
  have he : Projectivization.mk' ℂ v = p := mk_rep _
  rw [ContinuousAt, ← he, ← Projectivization.isOpenQuotientMap_mk'.map_nhds_eq, tendsto_map'_iff]
  change ContinuousAt (coord i ∘ Projectivization.mk' ℂ) v
  have eq : (coord i ∘ Projectivization.mk' ℂ : {w : Rep // w ≠ 0} → Patch) =
      fun w ↦ ratio i w.val := funext fun w ↦ coord_mk _ _ _
  rw [eq]
  have h (k : Fin 3) : ContinuousAt (fun w : {w : Rep // w ≠ 0} ↦ w.val k) v :=
    ((continuous_apply k).comp continuous_subtype_val).continuousAt
  exact ((h (i 1)).div (h (i 0)) hp).prodMk ((h (i 2)).div (h (i 0)) hp)

def chartP (i : Order) : OpenPartialHomeomorph Plane Patch where
  source := patch i
  target := univ
  toFun := coord i
  invFun := point i
  map_source' _ _ := mem_univ _
  map_target' z _ := point_mem i z
  left_inv' := point_coord i
  right_inv' z _ := coord_point i z
  open_source := patch_open i
  open_target := isOpen_univ
  continuousOn_toFun := fun p hp ↦ (coord_continuous _ p hp).continuousWithinAt
  continuousOn_invFun := (point_continuous i).continuousOn

def front : Order := Equiv.refl _
def back : Order := Equiv.swap 0 2
def middle : Order := Equiv.swap 0 1

open Classical in
def orderAt (p : Plane) : Order :=
  if p ∈ patch front then front else if p ∈ patch back then back else middle

theorem cover (p : Plane) : p ∈ patch (orderAt p) := by
  unfold orderAt
  split
  · assumption
  split
  · assumption
  next ha hc =>
    have h₀ : p.rep 0 = 0 := not_not.mp ha
    have h₂ : p.rep 2 = 0 := not_not.mp hc
    change p.rep 1 ≠ 0
    intro h₁
    apply p.rep_ne_zero
    funext k
    fin_cases k <;> simp [h₀,h₁,h₂]

scoped instance planeCharts : ChartedSpace Patch Plane where
  atlas := range chartP
  chartAt p := chartP (orderAt p)
  mem_chart_source := cover
  chart_mem_atlas _ := ⟨_,rfl⟩

local notation "K" => 𝓘(ℂ, Patch)
local notation "J" => 𝓘(ℂ, ℂ)

scoped instance planeManifold : IsManifold K 1 Plane := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  let U := ((chartP i).symm.trans (chartP j)).source
  have h (z : Patch) (hz : z ∈ U) : lift i z (j 0) ≠ 0 :=
    (mk_mem j _ _).mp hz.2
  suffices ContDiffOn ℂ 1 (fun z ↦ coord j (point i z)) U from this.mono inter_subset_left
  have hc (k : Fin 3) := (lift_smooth i k).contDiffOn (s := U)
  apply (((hc (j 1)).div (hc (j 0)) h).prodMk ((hc (j 2)).div (hc (j 0)) h)).congr
  intro z _
  exact coord_mk _ _ _

theorem proportional (v w : Rep) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔
      ∀ i j, v i * w j = v j * w i := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,rfl⟩ i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    change w j ≠ 0 at hj
    refine ⟨v j / w j, ?_⟩
    funext i
    change v j / w j * w i = v i
    field_simp
    rw [← h i j,mul_comm (w j)]

scoped instance planeHausdorff : T2Space Plane := by
  let R := {w : Rep // w ≠ 0}
  let q : R → Plane := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  have h := hq.prodMap hq
  apply t2_iff_isClosed_diagonal.mpr
  have hc : IsClosed (Prod.map q q ⁻¹' diagonal Plane) := by
    have he : Prod.map q q ⁻¹' diagonal Plane =
        ⋂ i, ⋂ j, {z : R × R | z.1.val i * z.2.val j = z.1.val j * z.2.val i} := by
      ext z
      simp only [mem_iInter,mem_ofPred_eq]
      exact proportional z.1.val z.2.val z.1.property z.2.property
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    have ha (k : Fin 3) : Continuous (fun z : R ↦ z.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact isClosed_eq (((ha i).comp continuous_fst).mul ((ha j).comp continuous_snd))
      (((ha j).comp continuous_fst).mul ((ha i).comp continuous_snd))
  rw [← isOpen_compl_iff, ← image_preimage_eq (diagonal Plane)ᶜ h.surjective]
  exact h.isOpenMap _ hc.isOpen_compl

/-- Equation of the smooth conic on homogeneous classes. -/
def locus := {p : Plane | p.rep 0 * p.rep 2 = p.rep 1 ^ 2}

theorem mem_locus (v : Rep) (h : v ≠ 0) :
    Projectivization.mk ℂ v h ∈ locus ↔ v 0 * v 2 = v 1 ^ 2 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h
  unfold locus
  rw [mem_ofPred_eq,← ha]
  change ((a : ℂ) * v 0) * ((a : ℂ) * v 2) = ((a : ℂ) * v 1)^2 ↔ _
  rw [mul_mul_mul_comm, mul_pow, ← sq, mul_right_inj' (pow_ne_zero 2 a.ne_zero)]

def veronese : Sphere → Plane :=
  OnePoint.rec (C := fun _ ↦ Plane) (point back (chart 0)) (fun z ↦ point front (chart z))

@[simp] theorem veronese_finite (z : ℂ) : veronese ↑z = point front (chart z) := rfl
@[simp] theorem veronese_infty : veronese ∞ = point back (chart 0) := rfl

theorem veronese_reverse (z : ℂ) :
    veronese (switchChart ↑z) = point back (chart z) := by
  rcases eq_or_ne z 0 with rfl | h
  · rw [switch_zero,veronese_infty]
  rw [switch_coe h, veronese_finite,point,point,Projectivization.mk_eq_mk_iff']
  refine ⟨(z⁻¹)^2,?_⟩
  funext i
  fin_cases i
  · change (z⁻¹)^2 * z^2 = 1
    field_simp
  · change (z⁻¹)^2 * z = z⁻¹
    field_simp
  · change (z⁻¹)^2 * 1 = (z⁻¹)^2
    rw [mul_one]

theorem veronese_mem (p : Sphere) : veronese p ∈ locus := by
  induction p using OnePoint.rec with
  | infty =>
    rw [veronese_infty,point,mem_locus]
    change (0 : ℂ)^2 * 1 = 0^2
    simp
  | coe z =>
    rw [veronese_finite,point,mem_locus]
    change (1 : ℂ) * z^2 = z^2
    simp

theorem veronese_range : range veronese = locus := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact veronese_mem z
  intro hp
  have hn : p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0 ∨ p.rep 2 ≠ 0 := by
    by_contra! h
    apply p.rep_ne_zero
    funext i
    fin_cases i <;> simp [h]
  rcases two_charts _ _ _ hp hn with ⟨ha,h⟩ | ⟨hc,h⟩
  · refine ⟨↑(p.rep 1 / p.rep 0),?_⟩
    rw [veronese_finite]
    refine Eq.trans ?_ (point_coord front p ha)
    congr 1
    change (_, (p.rep 1 / p.rep 0)^2) = (p.rep 1 / p.rep 0,p.rep 2 / p.rep 0)
    rw [h]
  · refine ⟨switchChart ↑(p.rep 1 / p.rep 2),?_⟩
    rw [veronese_reverse]
    refine Eq.trans ?_ (point_coord back p hc)
    congr 1
    change (_, (p.rep 1 / p.rep 2)^2) = (p.rep 1 / p.rep 2,p.rep 0 / p.rep 2)
    rw [h]

theorem not_front : veronese ∞ ∉ patch front := by
  rw [veronese_infty,point,mk_mem]
  exact not_not.mpr (by change (0:ℂ)^2 = 0; simp)

theorem veronese_injective : Function.Injective veronese := by
  intro x y he
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exact (not_front (he.symm ▸ point_mem front _)).elim
  · exact (not_front (he ▸ point_mem front _)).elim
  · have hc := congrArg (coord front) he
    rw [veronese_finite,veronese_finite,coord_point,coord_point] at hc
    exact congrArg OnePoint.some (congrArg Prod.fst hc)

theorem veronese_continuous : Continuous veronese := by
  have hd : Continuous chart := by unfold chart; fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact ((point_continuous front).comp hd).continuousAt
  | infty =>
    have hc : ContinuousAt (veronese ∘ switchChart) (switchChart ∞) := by
      rw [switch_infty,OnePoint.continuousAt_coe]
      change ContinuousAt (fun x : ℂ ↦ veronese (switchChart ↑x)) 0
      simp only [veronese_reverse]
      exact ((point_continuous back).comp hd).continuousAt
    simpa only [Function.comp_def,switch_involutive _] using
      hc.comp (switch_continuous.continuousAt (x := ∞))

theorem veronese_embedding : IsClosedEmbedding veronese :=
  veronese_continuous.isClosedEmbedding veronese_injective

theorem conic_compact : IsCompact locus := by
  rw [← veronese_range]
  exact isCompact_range veronese_continuous

theorem conic_connected : IsConnected locus := by
  rw [← veronese_range]
  exact isConnected_range veronese_continuous

@[simp] theorem order_front (z : ℂ) : orderAt (veronese ↑z) = front := by
  rw [orderAt, ite_eq_left (show veronese ↑z ∈ patch front from point_mem _ _)]

@[simp] theorem order_back : orderAt (veronese ∞) = back := by
  rw [orderAt, ite_eq_right not_front, ite_eq_left
    (show veronese ∞ ∈ patch back from point_mem _ _)]

theorem chart_formula (p : Sphere) :
    writtenInExtChartAt J K p veronese = chart := by
  funext z
  change coord (orderAt (veronese p)) (veronese ((chartAt ℂ p).symm z)) = _
  induction p using OnePoint.rec with
  | coe x =>
    rw [order_front]
    exact coord_point front (chart z)
  | infty =>
    rw [order_back]
    change coord back (veronese (switchChart ↑z)) = _
    rw [veronese_reverse,coord_point]

def parameter (p : Sphere) : ℂ := chartAt ℂ p p

theorem chart_deriv (x : ℂ) : HasDerivAt chart (1,2*x) x := by
  have h := (hasDerivAt_id' x).pow 2
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] at h
  exact (hasDerivAt_id' x).prodMk h

theorem veronese_holomorphic : MDifferentiable J K veronese := by
  intro p
  rw [mdifferentiableAt_iff, chart_formula, modelWithCornersSelf_coe, range_id,
    differentiableWithinAt_univ]
  exact ⟨veronese_continuous.continuousAt,(chart_deriv _).differentiableAt⟩

theorem veronese_derivative (p : Sphere) (v : ℂ) :
    (mfderiv J K veronese p v : Patch) = (v,2*parameter p*v) := by
  rw [mfderiv, ite_eq_left (veronese_holomorphic p), chart_formula,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ, (chart_deriv _).hasFDerivAt.fderiv]
  change (v * 1,v * (2 * parameter p)) = _
  rw [mul_one,mul_comm v]

theorem veronese_immersion (p : Sphere) : Function.Injective (mfderiv J K veronese p) := by
  change Function.Injective (fun x : ℂ ↦ (mfderiv J K veronese p x : Patch))
  intro a b h
  have he : (mfderiv J K veronese p a : Patch) = (mfderiv J K veronese p b : Patch) := h
  rw [veronese_derivative, veronese_derivative] at he
  exact congrArg Prod.fst he

theorem induced_tangent (p : Sphere) (v : ℂ) :
    let t : Patch := mfderiv J K veronese p v
    plucker (parameter p) t.1 t.2 ∈ line (parameter p) := by
  rw [veronese_derivative]
  exact mem_line _ _

theorem fs_induced (p : Sphere) (v : ℂ) :
    let z := parameter p
    let t : Patch := mfderiv J K veronese p v
    fs z (z^2) t.1 t.2 = rho ‖z‖ * ‖v‖^2 := by
  rw [veronese_derivative]
  exact fs_restriction _ _

end NonlinearBKNMorphism.Subexamples.Conic.Projective
