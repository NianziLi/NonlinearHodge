import NonlinearBKNMorphism.Geometry.HodgeVariation.RadialCurveTrivialization
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Transport a full real period basis along the given marking. -/
theorem periodsThroughMarking (m : S ≃ₜ X) {g : ℕ} (hg : HasGenus S g) :
    HasGenus X g := by
  haveI : ConnectedSpace S := hg.1
  refine ⟨m.surjective.connectedSpace m.continuous, fun x => ?_⟩
  let s := m.symm x
  have hs : x = m s := (m.apply_symm_apply x).symm
  let f : Path x x → Path s s := fun p => p.map m.symm.continuous
  let k : Path s s → Path x x := fun p => (p.map m.continuous).cast hs hs
  have fk (p : Path s s) : f (k p) = p := by
    apply Path.ext
    funext t
    exact m.symm_apply_apply (p t)
  have kf (p : Path x x) : k (f p) = p := by
    apply Path.ext
    funext t
    exact m.apply_symm_apply (p t)
  obtain ⟨v,hv,hn⟩ := hg.2 s
  refine ⟨fun i => v i ∘ f, ?_, ?_⟩
  · intro i
    constructor
    · intro p q he
      exact (hv i).1 _ _ (he.map ⟨m.symm,m.symm.continuous⟩)
    · intro p q
      exact (congrArg (v i) (Path.map_trans p q m.symm.continuous)).trans ((hv i).2 _ _)
  · intro χ hχ
    have hc : Period s (χ ∘ k) := by
      constructor
      · intro p q h
        exact hχ.1 _ _ ((h.map ⟨m,m.continuous⟩).pathCast hs hs)
      · intro p q
        dsimp only [Function.comp_apply,k]
        rw [Path.map_trans,Path.cast_trans _ _ hs hs hs]
        exact hχ.2 _ _
    obtain ⟨c,hc,hu⟩ := hn _ hc
    refine ⟨c,?_,?_⟩
    · intro p
      simpa only [Function.comp_apply,kf] using hc (f p)
    · intro b hb
      apply hu
      intro p
      simpa only [Function.comp_apply,fk] using hb (k p)

/- Analytic continuation of local primitives defines an integral along
any continuous path. The increment of its real part is the real period. -/
variable [ChartedSpace ℂ X] {x : X}

def Realizes (ω : X → X → ℂ) (v : Path x x → ℝ) : Prop :=
  IsHolomorphicDifferential ω ∧ ∀ p : Path x x, ∃ F : I → ℂ,
    (F 1 - F 0).re = v p ∧
    ∀ t : I, ∃ u : ℂ → ℂ, let e := chartAt ℂ (p t)
      (∀ᶠ w in 𝓝 (e (p t)), HasDerivAt u (ω (p t) (e.symm w)) w) ∧
      ∀ᶠ r in 𝓝 t, F r = u (e (p r))

theorem constPrimitive {u : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, HasDerivAt u 0 w) : ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp h
  have hu (w : ℂ) (hw : w ∈ Metric.ball z r) : HasFDerivAt u (0 : ℂ →L[ℂ] ℂ) w := by
    simpa using (show HasDerivAt u 0 w from hU hw).hasFDerivAt
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  apply (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) _ _ hw (Metric.mem_ball_self hr)
  · exact fun v hv => (hu v hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hv,(hu v hv).fderiv]

theorem Realizes.relation {α β γ : X → X → ℂ} {v w u : Path x x → ℝ}
    (ha : Realizes α v) (hb : Realizes β w) (hc : Realizes γ u)
    (s t : ℝ) (he : ∀ y, γ y y = s * α y y + t * β y y) :
    ∀ p, u p = s * v p + t * w p := by
  intro p
  obtain ⟨A,hA,da⟩ := ha.2 p
  obtain ⟨B,hB,db⟩ := hb.2 p
  obtain ⟨C,hC,dc⟩ := hc.2 p
  let F := fun r => C r - (s * A r + t * B r)
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    let y := p r
    let e := chartAt ℂ y
    have hs : p r ∈ e.source := mem_chart_source ℂ y
    obtain ⟨a,ha',hfa⟩ := da r
    obtain ⟨b,hb',hfb⟩ := db r
    obtain ⟨c,hc',hfc⟩ := dc r
    let U := fun z => c z - (s * a z + t * b z)
    have hu : ∀ᶠ z in 𝓝 (e y), HasDerivAt U 0 z := by
      filter_upwards [ha',hb',hc',e.open_target.mem_nhds (e.map_source hs)] with z h₁ h₂ h₃ hz
      have hr : γ y (e.symm z) - (s * α y (e.symm z) + t * β y (e.symm z)) = 0 := by
        have h' := e.map_target hz
        have h0 := mem_chart_source ℂ (e.symm z)
        rw [← hc.1.2 y _ _ h' h0, ← ha.1.2 y _ _ h' h0, ← hb.1.2 y _ _ h' h0,
          he (e.symm z)]
        ring
      rw [← hr]
      exact h₃.sub ((h₁.const_mul _).add (h₂.const_mul _))
    have ht : Tendsto (fun l => e (p l)) (𝓝 r) (𝓝 (e y)) :=
      (e.continuousAt hs).tendsto.comp (p.continuous.tendsto r)
    filter_upwards [hfa,hfb,hfc,ht.eventually (constPrimitive hu)] with l la lb lc le
    dsimp only [F]
    rw [la,lb,lc,hfa.self_of_nhds,hfb.self_of_nhds,hfc.self_of_nhds]
    exact le
  have h := hF.apply_eq_of_preconnectedSpace 1 0
  have he' : C 1 - C 0 = s * (A 1 - A 0) + t * (B 1 - B 0) := by
    dsimp only [F] at h
    rw [sub_eq_sub_iff_sub_eq_sub.mp h]
    ring
  rw [← hC,← hA,← hB,he']
  simp

theorem proportional_of_genus {α β : X → X → ℂ}
    (h : ¬ GeometricGenusAtLeastTwo X) (ha : IsHolomorphicDifferential α)
    (hb : IsHolomorphicDifferential β) (hne : ∃ y, α y y ≠ 0) :
    ∃ c : ℂ, ∀ y, β y y = c * α y y := by
  have h' : ¬ ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → ∃ y, c * α y y + d * β y y ≠ 0 :=
    fun h' => h ⟨α,β,ha,hb,h'⟩
  push Not at h'
  obtain ⟨c,d,hn,he⟩ := h'
  have nd : d ≠ 0 := by
    intro hd
    obtain ⟨y,hy⟩ := hne
    have ht := he y
    rw [hd,zero_mul,add_zero] at ht
    exact mul_ne_zero (hn.resolve_right fun k => k hd) hy ht
  refine ⟨-c/d,fun y => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff nd,neg_mul,mul_comm]
  exact eq_neg_of_add_eq_zero_right (he y)

/-- If the marked surface has at least two handles, either its curve has
two independent differentials or some real additive period is not
realized by any holomorphic differential. This reduction isolates the
analytic existence statement without assuming it. -/
theorem genus_or_unrealized_period (m : S ≃ₜ X) {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) (x : X) : GeometricGenusAtLeastTwo X ∨
      ∃ χ : Path x x → ℝ, Period x χ ∧ ∀ ω : X → X → ℂ, ¬ Realizes ω χ := by
  classical
  obtain ⟨v,hv,hu⟩ := (periodsThroughMarking m hg).2 x
  have indep (i j k : Fin (2*g)) (hij : i ≠ j) (hik : i ≠ k) (s t : ℝ) :
      ¬ ∀ p, v i p = s * v j p + t * v k p := by
    intro he
    let c := fun l : Fin (2*g) => if l = i then (1:ℝ) else 0
    let d := fun l : Fin (2*g) => (if l = j then s else 0) + (if l = k then t else 0)
    have hc (p) : v i p = ∑ l, c l * v l p := by simp [c,ite_mul]
    have hd (p) : v i p = ∑ l, d l * v l p := by
      rw [he p]
      simp [d,add_mul,ite_mul,Finset.sum_add_distrib]
    have h := congrFun ((hu _ (hv i)).unique hc hd) i
    simp [c,d,hij,hik] at h
  by_cases h : GeometricGenusAtLeastTwo X
  · exact Or.inl h
  right
  by_contra! he
  let i : Fin (2*g) := ⟨0,by omega⟩
  let j : Fin (2*g) := ⟨1,by omega⟩
  let k : Fin (2*g) := ⟨2,by omega⟩
  have ij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have ik : i ≠ k := by intro e; have he' : (0:ℕ) = 2 := congrArg Fin.val e; omega
  have jk : j ≠ k := by intro e; have he' : (1:ℕ) = 2 := congrArg Fin.val e; omega
  obtain ⟨α,ha⟩ := he (v i) (hv i)
  obtain ⟨β,hb⟩ := he (v j) (hv j)
  obtain ⟨γ,hc⟩ := he (v k) (hv k)
  have hn : ∃ y, α y y ≠ 0 := by
    by_contra! hz
    exact indep i j k ij ik 0 0 (hb.relation hc ha 0 0 (fun y => by simp [hz]))
  obtain ⟨b,eb⟩ := proportional_of_genus h ha.1 hb.1 hn
  obtain ⟨c,ec⟩ := proportional_of_genus h ha.1 hc.1 hn
  have nb : b.im ≠ 0 := by
    intro h0
    have h' : (b.re : ℂ) = b := by apply Complex.ext <;> simp [h0]
    exact indep j i k ij.symm jk b.re 0 (ha.relation hc hb b.re 0
      (fun y => by rw [eb,h']; simp))
  let t := c.im / b.im
  let s := c.re - t * b.re
  have eq : c = s + (t:ℂ) * b := by
    apply Complex.ext
    · simp [s]
    · simp [t,div_mul_cancel₀ _ nb]
  apply indep k i j ik.symm jk.symm s t
  apply ha.relation hb hc
  intro y
  rw [ec,eb,eq]
  ring

/-- Li–Sheng, Nonlinear harmonic bundles, line 2851. The only unresolved
alternative is the existence of a real period lacking a holomorphic
representative. This is a reduction, not a proof of the Hodge existence
theorem. -/
theorem markedRigidityOrMissingPeriod
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hx : ComplexAtlas X) {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (ih : ContinuousMap.Homotopic
      (⟨fun s => h (m s), h.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z)))
    (ik : ContinuousMap.Homotopic
      (⟨fun s => k (m s), k.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z))) (x : X) :
    h = k ∨ ∃ χ : Path x x → ℝ, Period x χ ∧ ∀ ω : X → X → ℂ, ¬ Realizes ω χ := by
  apply (genus_or_unrealized_period m hg h2 x).imp_left
  exact fun hgenus => markedCurveIsomorphismRigidity hx hgenus m n h k hh hk ih ik

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
