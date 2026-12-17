import ComplexFiberBundle.Geometry.AssociatedBundles.PrincipalFrameLogarithms

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]

/-- Holomorphic sections of TY in arbitrary holomorphic coordinates. -/
def holoFields (Y : ComplexManifold.{u}) : Submodule ℂ (Y.carrier → Y.model) where
  carrier := {w | ∀ (p : Y.model → Y.carrier) (x : Y.model), Plot Y p x →
    ∀ f : Y.carrier → Y.model,
      (∀ᶠ z in 𝓝 (p x), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f z) →
      DifferentiableAt ℂ (fun z => td (modelI Y) 𝓘(ℂ,Y.model) f (p z) (w (p z))) x}
  zero_mem' := by
    intro p x hp f hf
    simp only [Pi.zero_apply,map_zero]
    apply differentiableAt_const
  add_mem' := by
    intro a b ha hb p x hp f hf
    simp only [Pi.add_apply,map_add]
    exact (ha p x hp f hf).add (hb p x hp f hf)
  smul_mem' := by
    intro c a ha p x hp f hf
    simp only [Pi.smul_apply,map_smul]
    exact (ha p x hp f hf).const_smul c

abbrev HField (Y : ComplexManifold.{u}) := ↥(holoFields Y)

variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

structure Coefficients (G : ComplexManifold.{u}) [Group G.carrier]
    (V : Type u) [AddCommGroup V] [Module ℂ V] where
  move : G.carrier → V →ₗ[ℂ] V
  on_one : ∀ v : V, move 1 v = v
  on_mul : ∀ (a b : G.carrier) (v : V), move (a * b) v = move a (move b v)

def adCoeff (P : PrincipalGeometry R S G) : Coefficients G G.model where
  move g := (adjoint G g).toLinearMap
  on_one v := by
    change td (modelI G) (modelI G) (innerMap G 1) 1 v = v
    have e : innerMap G (1 : G.carrier) = id := by
      funext z
      simp [innerMap]
    rw [e,differential_id G 1 v]
  on_mul a b v := by
    have e : innerMap G (a * b) = innerMap G a ∘ innerMap G b := by
      funext z
      simp [innerMap,mul_assoc]
    have eb : innerMap G b 1 = 1 := by simp [innerMap]
    change td (modelI G) (modelI G) (innerMap G (a * b)) 1 v =
      adjoint G a (adjoint G b v)
    rw [e,td_comp (inner_hol P b 1) (inner_hol P a (innerMap G b 1)),eb] <;> rfl

def Intertwines (A : Coefficients G V) (B : Coefficients G W)
    (T : V →ₗ[ℂ] W) : Prop :=
  ∀ g v, T (A.move g v) = B.move g (T v)

theorem compatible_neg {A : Coefficients G V} {B : Coefficients G W}
    {T : V →ₗ[ℂ] W} (h : Intertwines A B T) : Intertwines A B (-T) := by
  intro g v
  change -(T (A.move g v)) = B.move g (-(T v))
  rw [h g v,map_neg]

theorem compatible_id (A : Coefficients G V) :
    Intertwines A A (LinearMap.id : V →ₗ[ℂ] V) := fun _ _ => rfl

section Action

variable [MulAction G.carrier Y.carrier]

def orbitVector (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (v : G.model) (y : Y.carrier) : Y.model :=
  td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1 v

def pushedField (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (g : G.carrier) (w : HField Y)
    (y : Y.carrier) : Y.model :=
  td (modelI Y) (modelI Y) (fun z : Y.carrier => g • z)
    (g⁻¹ • y) (w.val (g⁻¹ • y))

theorem orbit_hol (h : HolomorphicAction G Y) (g : G.carrier) (y : Y.carrier) :
    MDifferentiableAt (modelI G) (modelI Y) (fun a : G.carrier => a • y) g := by
  unfold HolomorphicAction at h
  have d : MDifferentiableAt (modelI G) (modelI G) id g := mdifferentiableAt_id
  have c : MDifferentiableAt (modelI G) (modelI Y) (fun _ => y) g :=
    mdifferentiableAt_const
  exact (h _).comp g (d.prodMk c)

theorem translate_hol (h : HolomorphicAction G Y) (g : G.carrier) (y : Y.carrier) :
    MDifferentiableAt (modelI Y) (modelI Y) (fun z : Y.carrier => g • z) y := by
  unfold HolomorphicAction at h
  have c : MDifferentiableAt (modelI Y) (modelI G) (fun _ => g) y :=
    mdifferentiableAt_const
  have d : MDifferentiableAt (modelI Y) (modelI Y) id y := mdifferentiableAt_id
  exact (h _).comp y (c.prodMk d)

theorem orbitVector_hol (h : HolomorphicAction G Y) (v : G.model) :
    orbitVector G Y v ∈ holoFields Y := by
  intro p x hp f hf
  let m : G.model × Y.model → Y.carrier := fun z => decode G 1 z.1 • p z.2
  have hm : ∀ᶠ z in 𝓝 ((0 : G.model),x),
      MDifferentiableAt 𝓘(ℂ,G.model × Y.model) (modelI Y) m z := by
    have ng : ∀ᶠ z in 𝓝 (0 : G.model),
        MDifferentiableAt 𝓘(ℂ,G.model) (modelI G) (decode G 1) z := by
      filter_upwards [(centeredTarget_open G (1 : G.carrier)).mem_nhds
        (zero_mem_centeredTarget G 1)] with z hz
      exact decode_hol G hz
    filter_upwards [fst_near ng x,snd_near hp (0 : G.model)] with z hg hy
    have dfst : MDifferentiableAt 𝓘(ℂ,G.model × Y.model) 𝓘(ℂ,G.model) Prod.fst z :=
      (ContinuousLinearMap.fst ℂ G.model Y.model).differentiableAt.mdifferentiableAt
    have dsnd : MDifferentiableAt 𝓘(ℂ,G.model × Y.model) 𝓘(ℂ,Y.model) Prod.snd z :=
      (ContinuousLinearMap.snd ℂ G.model Y.model).differentiableAt.mdifferentiableAt
    have d₁ := hg.comp z dfst
    have d₂ := hy.comp z dsnd
    have act := h
    unfold HolomorphicAction at act
    exact (act _).comp z (d₁.prodMk d₂)
  have e : m (0,x) = p x := by
    change decode G 1 0 • p x = p x
    rw [decode_zero,one_smul]
  have hf' : ∀ᶠ z in 𝓝 (m (0,x)), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f z := by
    rw [e]
    exact hf
  have n : ∀ᶠ z in 𝓝 ((0 : G.model),x), DifferentiableAt ℂ (f ∘ m) z := by
    filter_upwards [hm,hm.self_of_nhds.continuousAt.tendsto.eventually hf'] with z hz hzf
    exact mdifferentiableAt_iff_differentiableAt.mp (hzf.comp z hz)
  let w := td (modelI G) 𝓘(ℂ,G.model) (encode G 1) 1 v
  have d := partial_holomorphic (f ∘ m) (fun _ => 0) x w
    (by apply differentiableAt_const) n
  apply d.congr_of_eventuallyEq
  filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hf] with z hz
  have hd : MDifferentiableAt 𝓘(ℂ,G.model) (modelI G) (decode G 1) 0 :=
    decode_hol G (zero_mem_centeredTarget G 1)
  have ho := orbit_hol h (decode G 1 0) (p z)
  have hc := ho.comp (0 : G.model) hd
  have ht : MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f
      (((fun a : G.carrier => a • p z) ∘ decode G 1) 0) := by
    simpa only [Function.comp_apply,decode_zero,one_smul] using hz
  change td (modelI Y) 𝓘(ℂ,Y.model) f (p z)
      (td (modelI G) (modelI Y) (fun g : G.carrier => g • p z) 1 v) =
    td 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)
      (f ∘ ((fun a : G.carrier => a • p z) ∘ decode G 1)) 0
      (td (modelI G) 𝓘(ℂ,G.model) (encode G 1) 1 v)
  rw [td_comp hc ht,td_comp hd ho]
  simp only [Function.comp_apply,decode_zero,one_smul,chart_cancel]

theorem pushedField_hol (h : HolomorphicAction G Y) (g : G.carrier) (w : HField Y) :
    pushedField G Y g w ∈ holoFields Y := by
  intro p x hp f hf
  let a : Y.carrier → Y.carrier := fun y => g • y
  let q : Y.model → Y.carrier := fun z => g⁻¹ • p z
  have e (z : Y.model) : a (q z) = p z := by
    change g • (g⁻¹ • p z) = p z
    rw [← mul_smul,mul_inv_cancel,one_smul]
  have hq : Plot Y q x := by
    filter_upwards [hp] with z hz
    exact (translate_hol h g⁻¹ (p z)).comp z hz
  have ha (y : Y.carrier) : MDifferentiableAt (modelI Y) (modelI Y) a y :=
    translate_hol h g y
  have hn : ∀ᶠ y in 𝓝 (a (q x)), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f y := by
    rw [e]
    exact hf
  have hc : ∀ᶠ y in 𝓝 (q x), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) (f ∘ a) y := by
    filter_upwards [(ha (q x)).continuousAt.tendsto.eventually hn] with y hy
    exact hy.comp y (ha y)
  have d := w.property q x hq (f ∘ a) hc
  apply d.congr_of_eventuallyEq
  filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hf] with z hz
  have hz' : MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f (a (q z)) := by
    rw [e]
    exact hz
  change td (modelI Y) 𝓘(ℂ,Y.model) f (p z)
      (td (modelI Y) (modelI Y) a (q z) (w.val (q z))) =
    td (modelI Y) 𝓘(ℂ,Y.model) (f ∘ a) (q z) (w.val (q z))
  rw [td_comp (ha (q z)) hz',e]

def infinitesimal (h : HolomorphicAction G Y) : G.model →ₗ[ℂ] HField Y where
  toFun v := ⟨orbitVector G Y v,orbitVector_hol h v⟩
  map_add' v w := by
    apply Subtype.ext
    funext y
    exact map_add (td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1) v w
  map_smul' c v := by
    apply Subtype.ext
    funext y
    exact map_smul (td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1) c v

def fieldMap (h : HolomorphicAction G Y) (g : G.carrier) : HField Y →ₗ[ℂ] HField Y where
  toFun w := ⟨pushedField G Y g w,pushedField_hol h g w⟩
  map_add' u v := by
    apply Subtype.ext
    funext y
    exact map_add (td (modelI Y) (modelI Y) (fun z : Y.carrier => g • z) (g⁻¹ • y))
      (u.val (g⁻¹ • y)) (v.val (g⁻¹ • y))
  map_smul' c v := by
    apply Subtype.ext
    funext y
    exact map_smul (td (modelI Y) (modelI Y) (fun z : Y.carrier => g • z) (g⁻¹ • y))
      c (v.val (g⁻¹ • y))

def fieldCoeff (h : HolomorphicAction G Y) : Coefficients G (HField Y) where
  move := fieldMap h
  on_one w := by
    apply Subtype.ext
    funext y
    change td (modelI Y) (modelI Y) (fun z : Y.carrier => (1 : G.carrier) • z)
      ((1 : G.carrier)⁻¹ • y) (w.val ((1 : G.carrier)⁻¹ • y)) = w.val y
    simp only [inv_one,one_smul]
    exact differential_id Y y (w.val y)
  on_mul a b w := by
    apply Subtype.ext
    funext y
    change td (modelI Y) (modelI Y) (fun z : Y.carrier => (a * b) • z)
        ((a * b)⁻¹ • y) (w.val ((a * b)⁻¹ • y)) =
      td (modelI Y) (modelI Y) (fun z : Y.carrier => a • z) (a⁻¹ • y)
        (td (modelI Y) (modelI Y) (fun z : Y.carrier => b • z)
          (b⁻¹ • (a⁻¹ • y)) (w.val (b⁻¹ • (a⁻¹ • y))))
    have e : (fun z : Y.carrier => (a * b) • z) =
        (fun z : Y.carrier => a • z) ∘ (fun z : Y.carrier => b • z) := by
      funext z
      exact mul_smul a b z
    let z := b⁻¹ • (a⁻¹ • y)
    have ez : b • z = a⁻¹ • y := by
      change b • (b⁻¹ • (a⁻¹ • y)) = a⁻¹ • y
      rw [← mul_smul,mul_inv_cancel,one_smul]
    have d := td_comp (translate_hol h b z) (translate_hol h a (b • z)) (w.val z)
    rw [ez] at d
    rw [e,mul_inv_rev,mul_smul]
    exact d

theorem field_move_iff (h : HolomorphicAction G Y) (g : G.carrier)
    (a b : HField Y) : b = (fieldCoeff h).move g a ↔
      ∀ y, b.val (g • y) = td (modelI Y) (modelI Y)
        (fun z : Y.carrier => g • z) y (a.val y) := by
  constructor
  · rintro rfl y
    change td (modelI Y) (modelI Y) (fun z : Y.carrier => g • z)
      (g⁻¹ • (g • y)) (a.val (g⁻¹ • (g • y))) = _
    rw [← mul_smul,inv_mul_cancel,one_smul]
  · intro e
    apply Subtype.ext
    funext y
    have d := e (g⁻¹ • y)
    rw [← mul_smul,mul_inv_cancel,one_smul] at d
    exact d

theorem infinitesimal_compatible (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) :
    Intertwines (adCoeff P) (fieldCoeff h) (infinitesimal h) := by
  intro g v
  apply Subtype.ext
  funext y
  have e : (fun t : G.carrier => t • y) ∘ innerMap G g =
      (fun z : Y.carrier => g • z) ∘ (fun t : G.carrier => t • (g⁻¹ • y)) := by
    funext t
    simp only [innerMap,Function.comp_apply,mul_smul]
  have d := congrArg (fun f : G.carrier → Y.carrier => td (modelI G) (modelI Y) f 1 v) e
  change td (modelI G) (modelI Y)
        ((fun t : G.carrier => t • y) ∘ innerMap G g) 1 v =
      td (modelI G) (modelI Y)
        ((fun z : Y.carrier => g • z) ∘ (fun t : G.carrier => t • (g⁻¹ • y))) 1 v at d
  rw [td_comp (inner_hol P g 1) (orbit_hol h (innerMap G g 1) y),
    td_comp (orbit_hol h 1 (g⁻¹ • y))
      (translate_hol h g ((1 : G.carrier) • (g⁻¹ • y)))] at d
  have eg : innerMap G g 1 = 1 := by simp [innerMap]
  rw [eg,one_smul] at d
  exact d

/-- The sign comes from the velocity of the horizontal graph of a
    right principal bundle, as in AssociatedBundle.tau. -/
def tauMap (h : HolomorphicAction G Y) : G.model →ₗ[ℂ] HField Y :=
  -(infinitesimal h)

theorem tau_compatible (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    Intertwines (adCoeff P) (fieldCoeff h) (tauMap h) :=
  compatible_neg (infinitesimal_compatible P h)

theorem action_differential (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    {g : S.carrier → G.carrier} {s : S.carrier}
    (hg : MDifferentiableAt (modelI S) (modelI G) g s)
    (v : S.model) (y : Y.carrier) (w : Y.model) :
    td ((modelI S).prod (modelI Y)) (modelI Y)
      (fun q : S.carrier × Y.carrier => g q.1 • q.2) (s,y) (v,w) =
    td (modelI Y) (modelI Y) (fun z : Y.carrier => g s • z) y w +
      (infinitesimal h (logarithmic S G g s v)).val (g s • y) := by
  let f : S.carrier × Y.carrier → Y.carrier := fun q => g q.1 • q.2
  let L := td ((modelI S).prod (modelI Y)) (modelI Y) f (s,y)
  have df : MDifferentiableAt ((modelI S).prod (modelI Y)) (modelI Y) f (s,y) := by
    have d₁ : MDifferentiableAt ((modelI S).prod (modelI Y)) (modelI S)
        Prod.fst (s,y) := mdifferentiableAt_fst
    have d₂ : MDifferentiableAt ((modelI S).prod (modelI Y)) (modelI Y)
        Prod.snd (s,y) := mdifferentiableAt_snd
    have act := h
    unfold HolomorphicAction at act
    exact (act _).comp (s,y) ((hg.comp (s,y) d₁).prodMk d₂)
  have ds : MDifferentiableAt (modelI S) (modelI S) id s := mdifferentiableAt_id
  have cy : MDifferentiableAt (modelI S) (modelI Y) (fun _ => y) s :=
    mdifferentiableAt_const
  have cs : MDifferentiableAt (modelI Y) (modelI S) (fun _ => s) y :=
    mdifferentiableAt_const
  have dy : MDifferentiableAt (modelI Y) (modelI Y) id y := mdifferentiableAt_id
  have d₁ : L (v,0) = td (modelI S) (modelI Y) (fun t => g t • y) s v := by
    have d := td_comp (ds.prodMk cy) df v
    rw [td_pair ds cy,differential_id S s v,differential_const S Y s y v] at d
    exact d.symm
  have d₂ : L (0,w) = td (modelI Y) (modelI Y) (fun z : Y.carrier => g s • z) y w := by
    have d := td_comp (cs.prodMk dy) df w
    rw [td_pair cs dy,differential_const Y S y s w,differential_id Y y w] at d
    exact d.symm
  let r : S.carrier → G.carrier := fun t => g t * (g s)⁻¹
  have dr : MDifferentiableAt (modelI S) (modelI G) r s := multiply_constant P hg _
  have er : r s = 1 := mul_inv_cancel _
  have e : (fun t => g t • y) = (fun a : G.carrier => a • (g s • y)) ∘ r := by
    funext t
    change g t • y = (g t * (g s)⁻¹) • (g s • y)
    rw [mul_smul,← mul_smul (g s)⁻¹ (g s),inv_mul_cancel,one_smul]
  have d₃ : td (modelI S) (modelI Y) (fun t => g t • y) s v =
      (infinitesimal h (logarithmic S G g s v)).val (g s • y) := by
    rw [e,td_comp dr (orbit_hol h (r s) (g s • y)),er] <;> rfl
  have pair : ((0,w) : S.model × Y.model) + (v,0) = (v,w) := by
    apply Prod.ext <;> simp
  change L (v,w) = _
  rw [← pair,map_add,d₂,d₁,d₃]

end Action

end NzLean.ComplexGeometry.Theorem237
end
