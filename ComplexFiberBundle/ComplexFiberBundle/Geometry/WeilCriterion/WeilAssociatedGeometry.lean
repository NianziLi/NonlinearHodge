import ComplexFiberBundle.Geometry.WeilCriterion.WeilTransitionDerivative
noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieAlgebras (IsReductiveComplexGroup)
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
namespace ProductAtlas
variable (D : ProductAtlas k e g) {i j : κ} {c d y : Y.carrier} {x : X} {s : B.carrier}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] {shift : κ → κ → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G) (frames : bundle.FormCoordinates O g change shift)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames e) (A : Joint G Y)

/-- Orbit Jacobian in the actual receiving chart, in graph-slope convention. -/
def evaluate (a : κ × Y.carrier) (x : X) : P →L[ℂ] Y.model :=
  (jac G Y 1 a.2 (fun t : G.carrier => t • D.read a.1 x)).comp frames.lieFrame.toContinuousLinearMap

include A in
theorem evaluate_hol (hx : x ∈ U.U (i,c)) :
    MDifferentiableAt I(E) I(P →L[ℂ] Y.model) (D.evaluate bundle frames (i,c)) x := by
  let z := D.read i x
  let F : Y.model → G.model → Y.model :=
    fun a b => frame Y c (back G 1 b • back Y z a)
  obtain ⟨hi,hc⟩ := (D.domain i c x).mp hx
  have ha := (A.charts 1 z c (by simpa only [one_smul] using hc)).2
  have hs : ContDiffAt ℂ ∞ (fun p : Y.model × G.model => (p.2,p.1))
      (center Y z, center G 1) := contDiffAt_snd.prodMk contDiffAt_fst
  have hswap := ha.comp (center Y z, center G 1) hs
  have hF : ContDiffAt ℂ ∞ (Function.uncurry F) (center Y z, center G 1) := hswap
  have hd : ContDiffAt ℂ ∞ (fun a => fderiv ℂ (F a) (center G 1)) (center Y z) :=
    hF.fderiv (g := fun _ : Y.model => center G 1) contDiffAt_const (by simp)
  have h : DifferentiableAt ℂ
      (fun a => (fderiv ℂ (F a) (center G 1)).comp frames.lieFrame.toContinuousLinearMap)
      (center Y z) :=
    (hd.differentiableAt (by simp)).clm_comp (differentiableAt_const _)
  have hv := (frameHol (here Y z)).comp x (D.readHol hi)
  apply ((mdifferentiableAt_iff_differentiableAt.mpr h).comp x hv).congr_of_eventuallyEq
  filter_upwards [(D.readHol hi).continuousAt.preimage_mem_nhds
    ((frame Y z).open_source.mem_nhds (here Y z))] with t ht
  have htz : back Y z (frame Y z (D.read i t)) = D.read i t := (frame Y z).left_inv ht
  simp only [Function.comp_apply,F,htz]
  rfl

include A in
theorem evaluate_eq (hx : x ∈ U.U (i,c)) (v : P) :
    D.evaluate bundle frames (i,c) x v =
    td J(Y) J(Y) (frame Y c) (D.read i x) ((velocity A (frames.lieFrame v)).val (D.read i x)) := by
  let f₁ := fun t : G.carrier => t • D.read i x
  have h₁ : MDifferentiableAt J(G) J(Y) f₁ 1 := A.orbit _ _
  have he : f₁ 1 = D.read i x := one_smul _ _
  have h₂ : MDifferentiableAt J(Y) J(Y) (frame Y c) (f₁ 1) := by
    rw [he]
    exact frameHol ((D.domain i c x).mp hx).2
  have h := td_comp h₁ h₂ (frames.lieFrame v)
  rw [he] at h
  rw [velocity_apply]
  refine Eq.trans ?_ h
  change jac G Y 1 c f₁ (frames.lieFrame v) =
    td J(G) J(Y) (frame Y c ∘ f₁) 1 (frames.lieFrame v)
  unfold td mfderiv
  rw [ite_eq_left (h₂.comp 1 h₁)]
  simp only [mfld_simps,fderivWithin_univ]
  rfl

def actionCharts : ActionCharts k O g change shift where
  baseIndex := Prod.fst
  over := by
    rintro ⟨i,c⟩ ⟨x,hx⟩
    exact ((D.domain i c x).mp hx).1
  eval := D.evaluate bundle frames
  evalHol := by
    rintro ⟨i,c⟩ ⟨x,hx⟩
    exact D.evaluate_hol bundle frames A hx
  baseBlock := by
    rintro ⟨i,c⟩ ⟨j,d⟩ x hi hj v
    exact D.base_change hi hj v
  basePartial := by
    rintro ⟨i,c⟩ ⟨j,d⟩ x hi hj v
    have h := D.coordinate_change bundle frames gHol law A hi hj v 0
    rw [map_zero,map_zero,add_zero,← D.evaluate_eq bundle frames A hj] at h
    exact h
  fiberPartial := by
    rintro ⟨i,c⟩ ⟨j,d⟩ x hi hj w
    have a := ((D.domain i c x).mp hi).1
    have b := ((D.domain j d x).mp hj).1
    change (k.totalD (j,d) _ ((k.totalD (i,c) _).symm
      (0,D.evaluate bundle frames (i,c) x w))).2 =
      D.evaluate bundle frames (j,d) x (MonoidAlgebra.of ℂ G.carrier (g i j (f x)) • w)
    rw [D.evaluate_eq bundle frames A hi,D.coordinate_change bundle frames gHol law A hi hj,
      D.evaluate_eq bundle frames A hj,frames.adjoint,velocity_ad bundle A,
      D.transition i j x a b,move_eval A]
    have hz : frames.lieFrame (shift i j (f x) 0) = 0 := by
      rw [law i j (f x) a b]
      change td IC J(G) (fun t => g i j t * (g i j (f x))⁻¹) (f x)
        (td IC IC (e.chart i).symm (e.chart i (f x)) 0) = 0
      rw [map_zero,map_zero]
    rw [hz,map_zero]
    simp
variable (a : k.SlopeAtlas)

def sample (i : κ) (s : B.carrier) (hi : s ∈ O i) (v : ℂ)
    (y : Y.carrier) : Y.model :=
  a.slope (i,y) ⟨D.paste i s y,D.contains hi (here Y y)⟩ v

theorem sample_chart (hi : s ∈ O i) (hc : y ∈ (frame Y c).source) (v : ℂ) :
    td J(Y) J(Y) (frame Y c) y (D.sample a i s hi v y) =
      a.slope (i,c) ⟨D.paste i s y,D.contains hi hc⟩ v := by
  let t := D.paste i s y
  have ht : t ∈ U.U (i,y) := D.contains hi (here Y y)
  have hu : t ∈ U.U (i,c) := D.contains hi hc
  have he : D.read i t = y := D.right i s y hi
  let w := D.sample a i s hi v y
  have hor := a.overlap (i,y) (i,c) t ht hu v
  have hb : k.baseD (i,c) ⟨t,hu⟩ ((k.baseD (i,y) ⟨t,ht⟩).symm v) = v := by
    rw [D.base_derivative hu, ← D.base_derivative ht,ContinuousLinearEquiv.apply_symm_apply]
  have hw : td I(E) J(Y) (D.read i) t ((k.totalD (i,y) ⟨t,ht⟩).symm (v,w)) = w := by
    have r := D.read_inverse ht v w
    rw [he,centerD] at r
    exact r
  rw [hb,D.vertical hu,he] at hor
  exact (congrArg (td J(Y) J(Y) (frame Y c) y) hw.symm).trans hor.symm

theorem sample_mem (hi : s ∈ O i) (v : ℂ) : D.sample a i s hi v ∈ H0 Y := by
  intro c
  apply complexSmooth
  have hm : center Y c ∈ (frame Y c).target := (frame Y c).map_source (here Y c)
  filter_upwards [(frame Y c).open_target.mem_nhds hm] with z hz
  have hy : back Y c z ∈ (frame Y c).source := (frame Y c).map_target hz
  let t := D.paste i s (back Y c z)
  have hp : MDifferentiableAt J(Y) I(E) (fun r => D.paste i s (back Y c r)) z :=
    D.pasteHol (u := fun _ => s) mdifferentiableAt_const (backHol hz) hi
  obtain ⟨h,hh,J₁,hx,l,hl⟩ := a.hol (i,c) ⟨t,D.contains hi hy⟩
  let ev := ContinuousLinearMap.apply ℂ Y.model v
  have hd := ev.differentiableAt.comp_mdifferentiableAt (hh.comp z hp)
  apply (mdifferentiableAt_iff_differentiableAt.mp hd).congr_of_eventuallyEq
  filter_upwards [(frame Y c).open_target.mem_nhds hz,
    hp.continuousAt.preimage_mem_nhds (J₁.isOpen.mem_nhds hx)] with r hr hr'
  have hc : back Y c r ∈ (frame Y c).source := (frame Y c).map_target hr
  change jac Y Y (back Y c r) c id (D.sample a i s hi v (back Y c r)) =
    h (D.paste i s (back Y c r)) v
  rw [← frameD hc, D.sample_chart a hi hc v]
  exact congrArg ev (hl ⟨_,hr'⟩).symm

/-- The full holomorphic fiber field furnished by a global splitting.
Zero off the chart merely chooses a total representative. -/
def fields (i : κ) (s : B.carrier) : ℂ →ₗ[ℂ] H0 Y := by
  by_cases hi : s ∈ O i
  · refine { toFun := fun v => ⟨D.sample a i s hi v, D.sample_mem a hi v⟩
             map_add' := ?_, map_smul' := ?_ }
    · intro v w
      apply Subtype.ext
      funext z
      exact map_add (a.slope (i,z) ⟨_,D.contains hi (here Y z)⟩) v w
    · intro c v
      apply Subtype.ext
      funext z
      exact map_smul (a.slope (i,z) ⟨_,D.contains hi (here Y z)⟩) c v
  · exact 0

theorem fields_apply (hi : s ∈ O i) (v : ℂ) (y : Y.carrier) :
    (D.fields a i s v).val y = a.slope (i,y) ⟨D.paste i s y,D.contains hi (here Y y)⟩ v := by
  simp only [fields,hi,dite_eq_left]
  rfl

theorem fields_probe (hi : s ∈ O i) (v : ℂ) (y : Y.carrier) :
    MDifferentiableAt IC J(Y) (fun r => (D.fields a i r v).val y) s := by
  have hp : MDifferentiableAt IC I(E) (fun r => D.paste i r y) s :=
    D.pasteHol (u := id) (v := fun _ => y) mdifferentiableAt_id mdifferentiableAt_const hi
  obtain ⟨h,hh,J₁,hx,l,hl⟩ := a.hol (i,y) ⟨_,D.contains hi (here Y y)⟩
  let ev := ContinuousLinearMap.apply ℂ Y.model v
  have hd := ev.differentiableAt.comp_mdifferentiableAt (hh.comp s hp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(O i).isOpen.mem_nhds hi,
    hp.continuousAt.preimage_mem_nhds (J₁.isOpen.mem_nhds hx)] with r hr hr'
  rw [D.fields_apply a hr]
  exact congrArg ev (hl ⟨_,hr'⟩).symm

theorem fields_scalar [FiniteDimensional ℂ (H0 Y)] (i : κ) (v : ℂ)
    (p : Module.Dual ℂ (H0 Y)) :
    MDifferentiableOn IC IC (fun s => p (D.fields a i s v)) (O i) := by
  let H : Submodule ℂ (Module.Dual ℂ (H0 Y)) := {
    carrier := {φ | ∀ t ∈ O i, MDifferentiableAt IC IC (fun b => φ (D.fields a i b v)) t}
    zero_mem' := fun _ _ => mdifferentiableAt_const
    add_mem' := fun ha hb t ht => (ha t ht).add (hb t ht)
    smul_mem' := fun c l hl t ht => mdifferentiableAt_const.smul (hl t ht) }
  have ann : H.dualCoannihilator = ⊥ := by
    refine H.dualCoannihilator.eq_bot_iff.mpr ?_
    intro w hw
    apply Subtype.ext
    funext z
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (w.val z)).mp
    intro ψ
    apply (Submodule.mem_dualCoannihilator w).mp hw (ψ.comp (fieldValue Y z))
    intro t ht
    exact ψ.toContinuousLinearMap.differentiableAt.comp_mdifferentiableAt (D.fields_probe a ht v z)
  have htop : H = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H),ann,Submodule.dualAnnihilator_bot]
  have hp : p ∈ H := by rw [htop]; exact Submodule.mem_top
  exact fun t ht => (hp t ht).mdifferentiableWithinAt
include gHol law A in
theorem fields_overlap (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) :
    D.fields a j s (change i j s v) =
      moveFields A.charts (g i j s) (D.fields a i s v) +
      velocity A (frames.lieFrame (shift i j s v)) := by
  apply Subtype.ext
  funext z
  obtain ⟨y,rfl⟩ : ∃ y : Y.carrier, g i j s • y = z :=
    ⟨(g i j s)⁻¹ • z,smul_inv_smul _ _⟩
  let t := D.paste i s y
  let u := g i j s • y
  have ht : f t = s := D.over i s y hi
  have hy : D.read i t = y := D.right i s y hi
  have hu : D.read j t = u := by
    rw [D.transition i j t (ht ▸ hi) (ht ▸ hj),ht,hy]
  have ht' : D.paste j s u = t := by
    have r := D.left j t (ht ▸ hj)
    rw [ht,hu] at r
    exact r
  have hti : t ∈ U.U (i,y) := D.contains hi (here Y y)
  have htj : t ∈ U.U (j,u) := (D.domain j u t).mpr ⟨ht ▸ hj,hu.symm ▸ here Y u⟩
  let w := a.slope (i,y) ⟨t,hti⟩ v
  have h := a.overlap (i,y) (j,u) t hti htj v
  rw [D.base_change hti htj,ht] at h
  have hh := D.coordinate_change bundle frames gHol law A hti htj v w
  rw [hy,hu,centerD,centerD,ht] at hh
  change (D.fields a j s (change i j s v)).val u =
    (moveFields A.charts (g i j s) (D.fields a i s v)).val (g i j s • y) +
    (velocity A (frames.lieFrame (shift i j s v))).val u
  rw [move_eval A,D.fields_apply a hi,D.fields_apply a hj]
  have Xeq : (⟨D.paste j s u,D.contains hj (here Y u)⟩ : U.U (j,u)) = ⟨t,htj⟩ :=
    Subtype.ext ht'
  rw [Xeq,h]
  exact hh.trans (add_comm _ _)


theorem projected_hol [FiniteDimensional ℂ P] [FiniteDimensional ℂ (H0 Y)]
    (p : H0 Y →ₗ[ℂ] G.model) (i : κ) :
    MDifferentiableOn IC I(ℂ →L[ℂ] P)
      (fun s => (frames.lieFrame.symm.toLinearEquiv.toLinearMap.comp
        (p.comp (D.fields a i s))).toContinuousLinearMap) (O i) := by
  let test (z : ℂ × Module.Dual ℂ P) : Module.Dual ℂ (ℂ →L[ℂ] P) :=
    z.2.comp (ContinuousLinearMap.apply ℂ P z.1).toLinearMap
  apply mdifferentiableOn_of_separating_tests _ _ test
  · intro T hT
    apply ContinuousLinearMap.ext
    intro v
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun l => hT (v,l))
  · rintro ⟨v,l⟩
    exact D.fields_scalar a i v
      (l.comp (frames.lieFrame.symm.toLinearEquiv.toLinearMap.comp p))

variable [LieGroup J(G) ⊤ G.carrier] [ConnectedSpace G.carrier]

include D A gHol law in
theorem forms_of_splitting [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier]
    (red : IsReductiveComplexGroup G) (h : k.holomorphicSequence.HasGlobalSplitting) :
    Nonempty (ConnectionForms O g change shift) := by
  obtain ⟨b⟩ := k.hasGlobalSplitting_iff_slopes.mp h
  obtain ⟨p,hp,hpq⟩ := projection bundle A red
  let : FiniteDimensional ℂ P := FiniteDimensional.of_injective
    frames.lieFrame.toLinearEquiv.toLinearMap frames.lieFrame.injective
  refine ⟨⟨fun i s => (frames.lieFrame.symm.toLinearEquiv.toLinearMap.comp
    (p.comp (D.fields b i s))).toContinuousLinearMap, D.projected_hol bundle frames b p, ?_⟩⟩
  intro i j s hi hj v
  change frames.lieFrame.symm (p (D.fields b j s (change i j s v))) =
    MonoidAlgebra.of ℂ G.carrier (g i j s) • frames.lieFrame.symm (p (D.fields b i s v)) +
      shift i j s v
  apply frames.lieFrame.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,map_add,frames.adjoint,
    ContinuousLinearEquiv.apply_symm_apply,D.fields_overlap bundle frames gHol law A b hi hj,
    map_add,hpq,hp]

include D gHol law A in
theorem principalAssociated (red : IsReductiveComplexGroup G) :
    (∀ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (Nonempty (ConnectionForms O g change shift) →
      k.holomorphicSequence.HasGlobalSplitting ∧ ∃ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (∀ [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier],
      k.holomorphicSequence.HasGlobalSplitting ↔ Nonempty (ConnectionForms O g change shift)) := by
  let C := D.actionCharts bundle frames gHol law A
  have automatic : ∀ σ : k.HolomorphicLift, FlatInCharts σ :=
    fun σ => holomorphicLift_flat σ k.inverseHol_of_atlas
  refine ⟨automatic,?_,?_⟩
  · rintro ⟨b⟩
    exact ⟨C.hasGlobalSplitting_of_forms b, C.globalLift b, automatic _⟩
  · intro _ _
    exact ⟨D.forms_of_splitting bundle frames gHol law A red,
      fun ⟨b⟩ => C.hasGlobalSplitting_of_forms b⟩

end ProductAtlas
end NonlinearHodge.PaperGeometry.Weil.Associated
