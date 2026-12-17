import ComplexFiberBundle.Geometry.PeriodMaps.PeriodGermCharts

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

/-- Test germs over a prescribed base with values in the analytic product F ×ₛ A. -/
abbrev ProductGerm :=
  {p : Germ (𝓝 t) (LPoint (OrbitSpace V.fiber) (D k)) //
    ∃ x : T → LPoint (OrbitSpace V.fiber) (D k), p = Germ.ofFun x ∧
    ∀ᶠ u in 𝓝 t, V.productAtlas.MapHolAt x u ∧ orbitBase V.fiber (x u).base = g u}

variable (i : I) (hi : g t ∈ (V.ch i).base.source)

include hi in
theorem product_near_iff (x : T → LPoint (OrbitSpace V.fiber) (D k)) :
    (∀ᶠ u in 𝓝 t, V.productAtlas.MapHolAt x u ∧ orbitBase V.fiber (x u).base = g u) ↔
      (∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (V.fCoordinate i ∘ x) u) ∧
      (∀ᶠ u in 𝓝 t, V.OrbitHolAt (LPoint.base ∘ x) u ∧ orbitBase V.fiber (x u).base = g u) := by
  constructor
  · intro h
    have hi' : orbitBase V.fiber (x t).base ∈ (V.ch i).base.source := by
      rw [h.self_of_nhds.2]
      exact hi
    obtain ⟨e,he,hy⟩ := V.sheetAtFrame i _ hi'
    have hs := (h.self_of_nhds.1 ⟨i,e,he⟩ hy).1
    rw [← eventually_and]
    filter_upwards [h,hs] with u hu hv
    have hd := (V.productHolAt_iff u i ((V.ch i).base_of_source he hv)).mp hu.1
    exact ⟨hd.2,hd.1,hu.2⟩
  · rintro ⟨hd,h⟩
    have hi' : orbitBase V.fiber (x t).base ∈ (V.ch i).base.source := by
      rw [h.self_of_nhds.2]
      exact hi
    obtain ⟨e,he,hy⟩ := V.sheetAtFrame i _ hi'
    have hs := h.self_of_nhds.1.1.eventually_mem (e.open_source.mem_nhds hy)
    filter_upwards [h,hd,hs] with u hu hdu hv
    exact ⟨(V.productHolAt_iff u i ((V.ch i).base_of_source he hv)).mpr ⟨hu.1,hdu⟩,hu.2⟩

/-- Reconstruct a product point from its torus value and its F coordinate. -/
def fromCoordinate (v : D k) (y : OrbitSpace V.fiber) : LPoint (OrbitSpace V.fiber) (D k) :=
  ⟨y, ((V.ch i).ff (orbitBase V.fiber y)).symm v⟩

theorem fCoordinate_from (v : D k) (y : OrbitSpace V.fiber) :
    V.fCoordinate i (V.fromCoordinate i v y) = v :=
  ((V.ch i).ff (orbitBase V.fiber y)).apply_symm_apply v

theorem from_fCoordinate (p : LPoint (OrbitSpace V.fiber) (D k)) :
    V.fromCoordinate i (V.fCoordinate i p) p.base = p := by
  cases p
  simp only [fromCoordinate,fCoordinate,ContinuousLinearEquiv.symm_apply_apply]

/-- Split holomorphic product germs into their F coordinate and actual A germ. -/
def productGermEquiv (hi : g t ∈ (V.ch i).base.source) :
    V.ProductGerm g t ≃ ↥(vectorGerms t (D k)) × V.OrbitGerm g t where
  toFun p :=
    (⟨Germ.map (V.fCoordinate i) p.val, by
        obtain ⟨x,ex,hx⟩ := p.property
        rw [ex]
        exact ⟨V.fCoordinate i ∘ x,rfl,((V.product_near_iff g t i hi x).mp hx).1⟩⟩,
      ⟨Germ.map LPoint.base p.val, by
        obtain ⟨x,ex,hx⟩ := p.property
        rw [ex]
        exact ⟨LPoint.base ∘ x,rfl,((V.product_near_iff g t i hi x).mp hx).2⟩⟩)
  invFun z := ⟨Germ.map₂ (V.fromCoordinate i) z.1.val z.2.val, by
    obtain ⟨v,ev,hv⟩ := z.1.property
    obtain ⟨y,ey,hy⟩ := z.2.property
    rw [← ev,ey]
    let x := fun u => V.fromCoordinate i (v u) (y u)
    refine ⟨x,rfl,(V.product_near_iff g t i hi x).mpr ⟨?_,hy⟩⟩
    have e : V.fCoordinate i ∘ x = v := funext fun u => V.fCoordinate_from i (v u) (y u)
    rw [e]
    exact hv⟩
  left_inv := by
    intro p
    obtain ⟨x,ex,_⟩ := p.property
    apply Subtype.ext
    change Germ.map₂ (V.fromCoordinate i) (Germ.map (V.fCoordinate i) p.val)
      (Germ.map LPoint.base p.val) = p.val
    rw [ex]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun u => V.from_fCoordinate i (x u))
  right_inv := by
    intro z
    obtain ⟨v,ev,_⟩ := z.1.property
    obtain ⟨y,ey,_⟩ := z.2.property
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Germ.map (V.fCoordinate i) (Germ.map₂ (V.fromCoordinate i) z.1.val z.2.val) =
        z.1.val
      rw [← ev,ey]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun u => V.fCoordinate_from i (v u) (y u))
    · change Germ.map LPoint.base (Germ.map₂ (V.fromCoordinate i) z.1.val z.2.val) = z.2.val
      rw [← ev,ey]
      rfl

theorem productGermEquiv_fst (p : V.ProductGerm g t) :
    (V.productGermEquiv g t i hi p).1.val = Germ.map (V.fCoordinate i) p.val := rfl

theorem productGermEquiv_snd (p : V.ProductGerm g t) :
    (V.productGermEquiv g t i hi p).2.val = Germ.map LPoint.base p.val := rfl

theorem productGermEquiv_symm (a : ↥(vectorGerms t (D k))) (b : V.OrbitGerm g t) :
    ((V.productGermEquiv g t i hi).symm (a,b)).val =
      Germ.map₂ (V.fromCoordinate i) a.val b.val := rfl

/-- A different F frame changes only the vector coordinate. -/
theorem productGermEquiv_change (j : I) (hj : g t ∈ (V.ch j).base.source)
    (p : V.ProductGerm g t) :
    (V.productGermEquiv g t j hj p).1.val =
      Germ.map₂ (fun s v => (V.ch j).ff s (((V.ch i).ff s).symm v))
        (Germ.ofFun g) (V.productGermEquiv g t i hi p).1.val ∧
    (V.productGermEquiv g t j hj p).2 = (V.productGermEquiv g t i hi p).2 := by
  refine ⟨?_,Subtype.ext rfl⟩
  obtain ⟨x,ex,hx⟩ := p.property
  rw [productGermEquiv_fst,productGermEquiv_fst,ex]
  change Germ.ofFun (l := 𝓝 t) (V.fCoordinate j ∘ x) =
    Germ.ofFun (fun u => (V.ch j).ff (g u) (((V.ch i).ff (g u)).symm
      (V.fCoordinate i (x u))))
  apply Germ.coe_eq.mpr
  filter_upwards [hx] with u hu
  simp only [Function.comp_apply,fCoordinate,hu.2,ContinuousLinearEquiv.symm_apply_apply]

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
