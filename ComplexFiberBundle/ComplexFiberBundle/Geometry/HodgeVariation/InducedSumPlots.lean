import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticFamilyMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

universe u v w
variable {Δ : Type u} {A : Δ → Type v} {B : Δ → Type w}

/-- Inducing plots along a component-preserving map commutes with disjoint
union. The same open parameter neighborhoods work in both directions. -/
theorem sumPlots_induced (s : ∀ d, Plots (B d)) (f : ∀ d, A d → B d) :
    inducedPlots (sumPlots s) (Sigma.map id f) =
      sumPlots (fun d => inducedPlots (s d) (f d)) := by
  funext P q
  apply propext
  constructor
  · intro h x
    obtain ⟨W,hW,hx,d,b,hb,he⟩ := h x
    have lift (p : Σ i, A i) (z : B d) (hp : Sigma.map id f p = ⟨d,z⟩) :
        ∃ a : A d, p = ⟨d,a⟩ ∧ f d a = z := by
      rcases p with ⟨i,a⟩
      change (⟨i,f i a⟩ : Σ j, B j) = ⟨d,z⟩ at hp
      cases hp
      exact ⟨a,rfl,rfl⟩
    choose a ha hf using fun t => lift (q (pin P W hW t)) (b t) (he t)
    refine ⟨W,hW,hx,d,a,?_,ha⟩
    change s d _ (fun t => f d (a t))
    rwa [funext hf]
  · exact sumPlots.map f (fun _ _ _ ha => ha)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
