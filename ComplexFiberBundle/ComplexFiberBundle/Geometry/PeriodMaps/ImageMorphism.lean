import ComplexFiberBundle.Geometry.PeriodMaps.FirstImageLinearMaps
import ComplexFiberBundle.Geometry.PeriodMaps.FirstImageSections

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

open TensorProduct

open LocalSheaf
variable (p : Products f)
  {A : Type} [CommRing A] {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, CommRing (M t)]
  (hp : ∀ s, BaseGermsLocal s P) (G : ∀ t, GermCoordinates t P (M t))

abbrev ZReg := imageReg p integerGerms_local integerCoordinates
abbrev HReg := imageReg p (analytic_local E) (analyticCoordinates E)
abbrev OReg := scalarReg (S := S) (analyticCoordinates E)

theorem good_Z : Good (ZReg p) := good_image p _ _
theorem good_H : Good (HReg E p) := good_image p _ _
theorem good_O : Good (OReg (S := S) E) :=
  good_scalar (analytic_local E) (analyticCoordinates E)

theorem regular_add (hm : RingCoordinates G)
    (h1 : ∀ s, scalarReg G s (fun _ => 1)) (s : S) (u v : ∀ t, ROne p hp G t)
    (hu : imageReg p hp G s u) (hv : imageReg p hp G s v) :
    imageReg p hp G s (fun t => u t + v t) := by
  simpa only [one_smul] using image_mix p hp G hm s (h1 s) (h1 s) hu hv

theorem regular_smul (hm : RingCoordinates G)
    (h0 : ∀ s, scalarReg G s (fun _ => 0)) (s : S)
    (a : ∀ t, M t) (u : ∀ t, ROne p hp G t)
    (ha : scalarReg G s a) (hu : imageReg p hp G s u) :
    imageReg p hp G s (fun t => a t • u t) := by
  simpa only [zero_smul,add_zero] using image_mix p hp G hm s ha (h0 s) hu hu

theorem regular_zero (hm : RingCoordinates G)
    (h0 : ∀ s, scalarReg G s (fun _ => 0)) (s : S) :
    imageReg p hp G s (fun _ => 0) := by
  obtain ⟨u,hu,-⟩ := (good_image p hp G).full s 0
  simpa only [zero_smul] using regular_smul p hp G hm h0 s _ u (h0 s) hu

theorem O_zero (s : S) : OReg E s (fun _ => 0) :=
  ⟨fun _ => 0,Eventually.of_forall fun _ => rfl⟩
theorem O_one (s : S) : OReg E s (fun _ => 1) :=
  ⟨fun _ => 1,Eventually.of_forall fun _ => rfl⟩

theorem H_zero (s : S) : HReg E p s (fun _ => 0) :=
  regular_zero p _ _ analytic_ring (O_zero E) s

theorem H_add (s : S) (u v : ∀ t, holomorphic E p t)
    (hu : HReg E p s u) (hv : HReg E p s v) :
    HReg E p s (fun t => u t + v t) :=
  regular_add p _ _ analytic_ring (O_one E) s u v hu hv

theorem H_smul (s : S) (a : ∀ t, AnalyticStalk E t) (u : ∀ t, holomorphic E p t)
    (ha : OReg E s a) (hu : HReg E p s u) :
    HReg E p s (fun t => a t • u t) :=
  regular_smul p _ _ analytic_ring (O_zero E) s a u ha hu

section Lifts
variable {Y : Type} [TopologicalSpace Y] {h : Y → T}
  (q : Products h) {e : Y → X}
  {D : Type} [CommRing D] {Q : ∀ t : T, Germ (𝓝 t) D → Prop}
  {N : T → Type} [∀ t, CommRing (N t)]
  (hq : ∀ t, BaseGermsLocal t Q) (L : ∀ t, GermCoordinates t Q (N t))

theorem image_lift (he : Continuous e) (hg : Continuous g)
    (sq : ∀ y, f (e y) = g (h y)) (k : A →+ D) (hk : PullsBaseGerms P Q g k)
    (t : T) (u : ∀ t, ROne p hp G (g t))
    (hu : inverse g (imageReg p hp G) t u) :
    imageReg q hq L t
      (fun z => liftGerm p.cont G L k q.cont he hg sq hk z (u z)) := by
  obtain ⟨v,⟨U,ht,a,hv⟩,ev⟩ := hu
  let w : ∀ z, ROne q hq L z :=
    fun z => liftGerm p.cont G L k q.cont he hg sq hk z (v (g z))
  have hw : imageReg q hq L t w := by
    refine ⟨along g hg U,ht,liftOne p.cont G L k q.cont he hg sq hk U a,?_⟩
    intro z hz
    exact congrArg (liftGerm p.cont G L k q.cont he hg sq hk z) (hv (g z) hz)
  apply (good_image q hq L).congr _ hw
  filter_upwards [ev] with z hz
  exact congrArg (liftGerm p.cont G L k q.cont he hg sq hk z) hz

end Lifts

theorem coefficient_regular (s : S) (x : ∀ s, lattice p s) (hx : ZReg p s x) :
    HReg E p s (fun u => coefficient E p u (x u)) :=
  image_lift p integerGerms_local integerCoordinates p (analytic_local E) (analyticCoordinates E)
    (e := id) continuous_id (g := id) continuous_id (fun _ => rfl)
    (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) s x
    ⟨x,hx,Eventually.of_forall fun _ => rfl⟩

theorem integralPull_regular (hg : Continuous g) (t : T) (x : ∀ t, lattice p (g t))
    (hx : inverse g (ZReg p) t x) :
    ZReg (p.change hg) t (fun u => integralPull p hg u (x u)) :=
  image_lift p integerGerms_local integerCoordinates (p.change hg)
    integerGerms_local integerCoordinates (continuous_second f g) hg cartesian
    (AddMonoidHom.id ℤ) (pullsIntegerGerms g hg) t x hx

theorem analyticPull_regular (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (t : T) (x : ∀ t, holomorphic E p (g t)) (hx : inverse g (HReg E p) t x) :
    HReg F (p.change hg.continuous) t (fun u => analyticPull E F p hg u (x u)) :=
  image_lift p (analytic_local E) (analyticCoordinates E) (p.change hg.continuous)
    (analytic_local F) (analyticCoordinates F) (continuous_second f g) hg.continuous cartesian
    (AddMonoidHom.id ℂ) (analytic_pull E F g hg) t x hx

abbrev sourceReg := tensor (fun _ : S => ℤ) (OReg E) (ZReg p)

theorem eta_regular (s : S) (u : ∀ y, AnalyticStalk E y ⊗[ℤ] lattice p y) :
    sourceReg E p s u ↔ HReg E p s (fun y => scalarMap E p y (u y)) := by
  apply tensor_iff (fun _ : S => ℤ) (good_O E) (good_Z p) (good_H E p)
    (fun t => (scalarMap E p t).toAddEquiv.toIntLinearEquiv) _ (H_zero E p) (H_add E p)
  intro t a v ha hv
  change HReg E p t (fun y => scalarMap E p y (a y ⊗ₜ[ℤ] v y))
  simp only [scalarMap_tmul]
  exact H_smul E p t a _ ha (coefficient_regular E p t v hv)

theorem iota_regular (hg : Continuous g) (t : T) (u : ∀ y, lattice p (g y)) :
    inverse g (ZReg p) t u ↔ ZReg (p.change hg) t (fun y => latticeMap p hg y (u y)) := by
  have h : ∀ v, inverse g (ZReg p) t v →
      ZReg (p.change hg) t (fun y => latticeMap p hg y (v y)) := by
    intro v hv
    simp only [latticeMap_apply]
    exact integralPull_regular p hg t v hv
  refine ⟨h u,fun hu => ?_⟩
  have hi := (good_Z p).inverse hg
  obtain ⟨v,hv,ev⟩ := hi.full t (u t)
  have he := (good_Z (p.change hg)).separated (h v hv) hu (congrArg (latticeMap p hg t) ev)
  exact hi.congr (he.mono fun y hy => (latticeMap p hg y).injective hy) hv

variable (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
abbrev stalkAlg (t : T) : Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) :=
  (pullStalk E F g hg t).toAlgebra

abbrev targetReg (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) :=
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  tensor (fun t : T => AnalyticStalk E (g t)) (OReg F) (inverse g (HReg E p))

theorem beta_regular (t : T) :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    ∀ u : (∀ y, AnalyticStalk F y ⊗[AnalyticStalk E (g y)] holomorphic E p (g y)),
    targetReg E F p hg t u ↔
      HReg F (p.change hg.continuous) t (fun y => analyticMap E F p hg y (u y)) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  intro u
  apply tensor_iff (fun y : T => AnalyticStalk E (g y)) (good_O F)
    ((good_H E p).inverse hg.continuous) (good_H F (p.change hg.continuous))
    (fun t => (analyticMap E F p hg t).toAddEquiv.toIntLinearEquiv) _
    (H_zero F (p.change hg.continuous)) (H_add F (p.change hg.continuous))
  intro z a v ha hv
  change HReg F (p.change hg.continuous) z
    (fun y => analyticMap E F p hg y (a y ⊗ₜ[AnalyticStalk E (g y)] v y))
  simp only [analyticMap_tmul]
  exact H_smul F (p.change hg.continuous) z a _ ha (analyticPull_regular E F p hg z v hv)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
