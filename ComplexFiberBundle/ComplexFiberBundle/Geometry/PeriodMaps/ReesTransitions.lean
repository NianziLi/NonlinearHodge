import ComplexFiberBundle.Geometry.PeriodMaps.ReesConnection

/-! Independence of the Rees action from flat markings and adapted frames. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


namespace Reframe
variable {a b d : HodgeFiber k} (g : Reframe a b) (h : Reframe b d)

def trans : Reframe a d where
  T := g.T.trans h.T
  U := g.U.trans h.U
  B := g.B.trans h.B
  j u := by simp only [ContinuousLinearEquiv.trans_apply,h.j,g.j]
  p v := by simp only [ContinuousLinearEquiv.trans_apply,h.p,g.p]
  integral m := by
    obtain ⟨n,e⟩ := g.integral m
    obtain ⟨l,h'⟩ := h.integral n
    exact ⟨l,by rw [ContinuousLinearEquiv.trans_apply,e,h']⟩
  integral' l := by
    obtain ⟨n,h'⟩ := h.integral' l
    obtain ⟨m,e⟩ := g.integral' n
    exact ⟨m,by rw [ContinuousLinearEquiv.trans_apply,e,h']⟩

theorem change_trans (t : ℂ) (z : Pair k) :
    (g.trans h).change t z = h.change t (g.change t z) := by
  by_cases ht : t = 0
  · subst t
    rw [change_zero,change_zero,change_zero]
    rfl
  · apply (punctured d ht).symm.injective
    change decode d t _ = decode d t _
    rw [decode_change _ ht,decode_change _ ht,decode_change _ ht]
    rfl

end Reframe

variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

def transition (i j : I) (s : S) (hi : s ∈ (V.ch i).base.source)
    (hj : s ∈ (V.ch j).base.source) :
    Reframe ((V.ch i).loc ((V.ch i).base s)) ((V.ch j).loc ((V.ch j).base s)) :=
  (marked (V.ch i) s hi).symm.trans (marked (V.ch j) s hj)

def baseChange (i j : I) (x : E) : E :=
  (V.ch j).base ((V.ch i).base.symm x)

/-- Two lifted sections on an overlap can differ by an integral period in
the second marking. The equation uses the actual varying splittings. -/
def SameSection (i j : I) (s : S) (t : ℂ) (z w : E → Pair k) : Prop :=
  ∃ n : ZVec k, ∀ᶠ a in 𝓝 s, ∀ (hi : a ∈ (V.ch i).base.source) (hj : a ∈ (V.ch j).base.source),
    w ((V.ch j).base a) =
      (transition V i j a hi hj).change t (z ((V.ch i).base a)) +
        translation ((V.ch j).loc ((V.ch j).base a)) t n

theorem covariant (i j : I) (s : S) (hi : s ∈ (V.ch i).base.source)
    (hj : s ∈ (V.ch j).base.source) (z w : E → Pair k)
    (hz : DifferentiableAt ℂ z ((V.ch i).base s))
    (hw : DifferentiableAt ℂ w ((V.ch j).base s)) (ξ : E) (t : ℂ)
    (hs : SameSection V i j s t z w) :
    extension (V.ch j) w ((V.ch j).base s)
        (fderiv ℂ (baseChange V i j) ((V.ch i).base s) ξ) t =
      (transition V i j s hi hj).change t (extension (V.ch i) z ((V.ch i).base s) ξ t) := by
  let c := V.ch i
  let d := V.ch j
  let x := c.base s
  let φ := baseChange V i j
  let g := transition V i j s hi hj
  have hx : x ∈ c.base.target := c.base.map_source hi
  have hy : d.base s ∈ d.base.target := d.base.map_source hj
  have h₀ : c.base.symm x = s := c.base.left_inv hi
  have he : φ x = d.base s := congrArg d.base h₀
  obtain ⟨n,hn⟩ := hs
  by_cases ht : t = 0
  · subst t
    have h₁ : (w (d.base s)).1 = g.U (z x).1 := by
      have hh := hn.self_of_nhds hi hj
      rw [Reframe.change_zero,translation_apply,zero_smul] at hh
      simpa only [Prod.fst_add,add_zero] using congrArg Prod.fst hh
    rw [extension_zero _ hy hw,extension_zero _ hx hz,Reframe.change_zero]
    change (0,d.ks _ (w (d.base s)).1 _) = (g.U 0,g.B (c.ks x (z x).1 ξ))
    rw [h₁,map_zero]
    exact congrArg (fun q => ((0 : D k),q)) (V.ks_change i j s hi hj (z x).1 ξ)
  have hφ : DifferentiableAt ℂ φ x :=
    V.baseHol i j x hx (show c.base.symm x ∈ d.base.source by rw [h₀]; exact hj)
  have hw' : DifferentiableAt ℂ (localDR d t w) (φ x) := by
    rw [he]
    exact localDR_diff d hy hw t
  have hlocal : (localDR d t w ∘ φ) =ᶠ[𝓝 x]
      fun y => g.T (localDR c t z y) + integerIn k n := by
    have hlim : Tendsto c.base.symm (𝓝 x) (𝓝 s) := h₀ ▸ c.base.symm.continuousAt hx
    filter_upwards [hlim hn,hlim (V.flatChange i j s hi hj),
      hlim (d.base.open_source.mem_nhds hj),c.base.open_target.mem_nhds hx]
      with y hrel hT hyj hyi
    let a := c.base.symm y
    have hai : a ∈ c.base.source := c.base.map_target hyi
    have hcx : c.base a = y := c.base.right_inv hyi
    have hT' : (transition V i j a hai hyj).T = g.T := hT
    change decode (d.loc (d.base a)) t (w (d.base a)) = _
    rw [hrel hai hyj,map_add,translation,decode_encode _ ht,Reframe.decode_change _ ht,hT']
    change g.T (localDR c t z (c.base a)) + _ = _
    rw [hcx]
  have e := hlocal.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hw' hφ,fderiv_add_const] at e
  have hlin := g.T.toContinuousLinearMap.hasFDerivAt.comp x
    (localDR_diff c hx hz t).hasFDerivAt
  have hr : fderiv ℂ (fun y => g.T (localDR c t z y)) x =
      g.T.toContinuousLinearMap.comp (fderiv ℂ (localDR c t z) x) := hlin.fderiv
  rw [hr,he] at e
  have ev : fderiv ℂ (localDR d t w) (d.base s) (fderiv ℂ φ x ξ) =
      g.T (fderiv ℂ (localDR c t z) x ξ) := congrArg (fun l : E →L[ℂ] H k => l ξ) e
  rw [← extension_nonzero _ hy hw _ ht, ← extension_nonzero _ hx hz _ ht,
    scaledGM,scaledGM,Reframe.change_encode,ev]
  rw [map_smul (transition V i j s hi hj).T]

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
