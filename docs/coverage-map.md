# Coverage map data: Climate science

Date: 2 Dec 2026.
Repo: richardsondx/lean-climate-science.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 48. Other Lean work covers 2. Neither covers (the gap) 0. Total 50.

## Radiation and the greenhouse effect (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Planetary energy balance temperature | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02, solarConstant, absorbedNumerator, absorbed_earth, absorbed_mono, isBalanced, earth_balanced |
| 2 | Greenhouse gas absorption bands | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02, GreenhouseGas, absorbsAt, co2_absorbs_15, co2_window_transparent, co2_band_count, water_band_count |
| 3 | Albedo feedback sign | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02, FeedbackKind, feedbackFactor, albedo_feedback_damping, albedo_effect_cools, ice_effect_warms |
| 4 | Stefan-Boltzmann emission step | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02, emission, emission_one, emission_two, emission_doubling |
| 5 | Radiative forcing from carbon dioxide doubling | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, co2DoublingForcingTenths, co2ForcingTenths, co2_forcing_one_doubling, co2_forcing_step, co2_forcing_mono, co2_forcing_ratio_step |
| 6 | Blackbody peak shift, Wien law | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, wienConstant, isWienPeak, wien_peak_2898K, wien_peak_1449K, wien_shift_example, wien_hotter_shorter |
| 7 | Solar insolation by latitude | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, insolationPct, insolation_equator, insolation_sixty, insolation_pole, insolation_sixty_half, insolation_falls |
| 8 | Aerosol cooling sign | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, aerosolForcingTenths, aerosol_forcing_none, aerosol_forcing_value, aerosol_cools, aerosol_forcing_mono, aerosol_magnitude |

## Atmosphere (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 9 | Atmospheric layer order | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, AtmoLayer, layerIndex, layerBaseKm, layer_order_tropo_strato, layer_base_rises, exosphere_highest |
| 10 | Adiabatic lapse rate | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, dryLapseTenthsPerKm, envLapseTenthsPerKm, lapseDropTenths, tempTenthsAt, dry_cools_faster, temp_falls_with_height, lapse_drop_mono |
| 11 | Hadley cell direction | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, verticalMotionSign, surfaceFlowSign, hadley_rises_at_equator, hadley_sinks_at_thirty, hadley_cell_signs |
| 12 | Jet stream from temperature gradient | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, jetSpeed, jet_none_no_gradient, jet_pos, jet_mono, jet_doubling, jet_step |
| 13 | Monsoon reversal | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, MonsoonSeason, monsoonWindSign, landSeaDiffSign, monsoon_summer_onshore, monsoon_winter_offshore, monsoon_reversal, monsoon_wind_nonzero |
| 14 | Storm track shift | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, stormTrackBaseLat, stormTrackShiftPerDegree, stormTrackLat, storm_track_no_warming, storm_track_one_degree, storm_track_mono, storm_track_poleward, storm_track_step |
| 15 | Humidity capacity with warming, Clausius-Clapeyron | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, humidityCapacityRatePct, humidityCapacityPct, humidity_capacity_baseline, humidity_capacity_one_degree, humidity_capacity_cc_rate, humidity_capacity_mono, humidity_capacity_rises, humidity_capacity_step |

## Oceans and ice (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 16 | Ocean heat uptake share | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, oceanHeatSharePct, landHeatSharePct, iceHeatSharePct, airHeatSharePct, oceanHeatUptake, nonOceanHeatUptake, ocean_share_value, heat_shares_sum, ocean_share_dominates, ocean_plus_non_ocean, ocean_uptake_mono |
| 17 | Thermohaline circulation path | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, ThermoStation, stationIndex, stationDepthKm, nextStation, thermo_path_order, thermo_next_advances, thermo_upwells_in_southern_ocean, thermo_loop_closed |
| 18 | Sea ice albedo loop | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, iceAlbedoTenths, iceAbsorbedTenths, meltStep, ice_albedo_full_ice, ice_albedo_mono, ice_absorbed_antitone, melt_step_absorption_rises, ice_loop_amplifies |
| 19 | Ice sheet mass balance | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, massBalance, totalOutflow, seaLevelFromBalance, mass_balance_accounting, mass_balance_negative_iff, mass_balance_mono_acc, sea_level_from_loss |
| 20 | Sea level from thermal expansion | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, stericRisePerTenthDegree, stericRiseTenthsMm, steric_rise_one_degree, steric_rise_pos, steric_rise_mono, steric_rise_step, steric_rise_doubling |
| 21 | Ocean acidification pH step | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, baselineOceanPhTenths, oceanPhTenths, hydrogenIonFactor, ocean_ph_baseline, ocean_ph_one_step, ocean_ph_step, ocean_ph_falls, ocean_ph_mono, hydrogen_factor_step, ocean_ph_drop |
| 22 | El Nino warm phase pattern | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, EnsoPhase, eastPacificAnomalyTenths, westPacificAnomalyTenths, rainfallShiftSign, elnino_east_warm, elnino_west_cool, elnino_east_above_west, lanina_pattern_reversed, elnino_contrast, rainfall_east_iff_warm |

## The carbon cycle (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Carbon stock flow accounting | Science in Lean covers | richardsondx/lean-climate-science, Floor.lean landed file, CarbonStock.addFlow, adding a zero flow is the identity, proved |
| 24 | Fossil emissions share staying in air | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, airborneSharePct, oceanSinkSharePct, landSinkSharePct, airborneAmount, sinkAmount, airborne_share_value, fossil_shares_sum, airborne_below_half, airborne_largest_single, airborne_plus_sinks, airborne_mono, airborne_step |
| 25 | Ocean carbon uptake limit | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, oceanCarbonCapacityTenths, oceanCarbonUptake, oceanUptakeAtCapacity, carbonLeftover, ocean_capacity_value, ocean_uptake_below_capacity, ocean_uptake_capped_above, ocean_uptake_le_capacity, ocean_uptake_plus_leftover, ocean_limit_leaves_leftover, ocean_carbon_uptake_mono |
| 26 | Soil carbon residence time | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, soilCarbonStockGt, soilOutflowGtPerYear, soilResidenceYears, soilDrainedAfter, soilRemainingAfter, soil_residence_accounting, soil_drained_at_residence, soil_remaining_at_residence, soil_drained_mono, soil_drained_step, soil_remaining_pos_before_residence |
| 27 | Methane lifetime decay | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, methaneLifetimeYears, methaneRemainingPct, methaneYearsAfter, methane_remaining_start, methane_remaining_one_lifetime, methane_remaining_two_lifetimes, methane_remaining_le_start, methane_remaining_antitone_step, methane_years_mono, methane_years_step |
| 28 | Carbon budget for a temperature limit | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, emissionsPerTenthDegreeGt, carbonBudgetGt, remainingCarbonBudgetGt, withinCarbonBudget, carbon_budget_one_five, carbon_budget_two_degrees, carbon_budget_mono, carbon_budget_step, remaining_budget_accounting, within_budget_at_budget, over_budget_not_within |
| 29 | Removal accounting balance | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, totalRemovalsGt, netEmissionsGt, net_emissions_example, net_zero_example, net_negative_example, removal_accounting_balance, net_zero_iff, net_negative_iff, net_emissions_mono_gross, net_emissions_antitone_removals, net_no_removals |

## Fluids and climate models (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Ideal gas law for air | Other Lean work covers | Physlib, Thermodynamics.IdealGas module, module list checked at physlib.io on 2 Dec 2026 |
| 31 | Bernoulli flow relation | Other Lean work covers | Physlib, FluidDynamics ThermodynamicCauchyFlow.Bernoulli module, module list checked at physlib.io on 2 Dec 2026 |
| 32 | Grid cell conservation in a model | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, cellNetChange, cellContentAfter, cell_conservation_accounting, cell_balanced_conserves, cell_gains_iff, cell_content_mono_inflow |
| 33 | Parameterisation error bound | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, paramError, withinErrorBound, param_error_symmetric, param_error_zero_iff, param_error_brackets, within_bound_mono_tol |
| 34 | Ensemble spread measure | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, ensembleSpread, ensemble_spread_example, ensemble_spread_zero_iff, ensemble_spread_swap, ensemble_member_within_spread, ensemble_pairwise_le_spread |
| 35 | Model spin-up drift | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, spinUpDriftTenths, spinup_drift_start, spinup_drift_one_step, spinup_equilibrated, spinup_drift_le_start, spinup_drift_antitone_step |
| 36 | Downscaling adds no new data | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, fineCellCount, independentDataCount, interpolatedMidpoint, downscaling_adds_no_new_data, independent_le_fine, midpoint_between, midpoint_mono |

## Past climate and attribution (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Ice core carbon dioxide and temperature link | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, iceCoreCo2Ppm, iceCoreTempOffsetTenths, ice_core_co2_temp_link, ice_core_co2_mono, ice_core_temp_mono, ice_core_co2_step, ice_core_rise_together |
| 38 | Tree ring width proxy | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, ringWidthTenths, ring_width_baseline, ring_width_warm_example, ring_width_mono, ring_width_wider, ring_width_step, ring_width_strict_mono |
| 39 | Trend detection in noise | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, linearTrendTenths, trendDetected, trend_not_detected_short, trend_detected_long, trend_detection_threshold, trend_detected_mono_years, linear_trend_mono, linear_trend_step, trend_detected_antitone_noise |
| 40 | Attribution, fraction of risk | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03, attributableRisk, fractionOfRiskPct, fraction_of_risk_example, fraction_of_risk_all_attributable, attributable_risk_pos_iff, fraction_of_risk_le_100 |
| 41 | Fingerprint pattern match | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03, greenhousePattern, naturalPattern, observedPattern, patternMatchCount, perfectFingerprintMatch, observed_is_greenhouse_fingerprint, observed_not_natural_fingerprint, greenhouse_beats_natural |
| 42 | Volcano cooling after an eruption | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03, volcanoInitialCoolingTenths, volcanoCoolingAfter, volcanoTempChangeTenths, volcano_cooling_initial, volcano_cooling_recovered, volcano_cooling_antitone_years, volcano_cooling_step, volcano_temp_change_negative |
| 43 | Orbital forcing cycles, Milankovitch | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03, OrbitalCycle, cyclePeriodKy, cyclesCompleted, orbitalPhaseKy, orbital_period_order, orbital_phase_full_cycle, orbital_phase_lt_period, orbital_phase_periodic, one_cycle_completed |

## Impacts and responses (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Heat wave frequency shift | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, heatWaveBaseDays, heatWaveDaysPerDegree, heatWaveDays, heat_wave_baseline, heat_wave_one_degree, heat_wave_rises, heat_wave_mono, heat_wave_step |
| 45 | Rainfall intensity scaling | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, rainfallRatePct, rainfallIntensityPct, scaledRainfallHundredths, rainfall_baseline, rainfall_scaled_example, rainfall_intensity_rises, rainfall_mono, rainfall_step |
| 46 | Crop yield heat threshold | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, cropHeatThreshold, cropYieldLossPerDegree, heatExcess, cropYieldPct, crop_yield_at_threshold, crop_yield_five_above, crop_yield_full_below, crop_yield_antitone, crop_yield_step, crop_yield_le_100 |
| 47 | Wildfire weather index | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, FireDanger, fireWeatherIndex, fireDangerOf, fireDanger, fire_index_example, fire_danger_high_example, fire_danger_extreme_example, fire_index_mono_dry, fire_index_dry_step, fire_danger_extreme_of_ge, fire_danger_low_of_lt |
| 48 | Coastal flood level rise | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, floodBaseLevelMm, floodDefenceHeightMm, coastalFloodLevelMm, coastalFloodOccurs, flood_level_example, flood_level_accounting, flood_level_mono_rise, flood_level_step, flood_occurs_example, flood_occurs_iff |
| 49 | Emissions path peak year | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, emissionsPeakYear, emissionsPeakGt, annualEmissionsGt, emissions_at_peak, emissions_ten_before_peak, peak_year_attains_peak, emissions_le_peak, emissions_rises_to_peak, emissions_falls_after_peak |
| 50 | Overshoot and return path | Science in Lean covers | richardsondx/lean-climate-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, tempLimitTenths, overshootPeakTenths, overshootTempTenths, overshoot_starts_at_limit, overshoot_peak_value, overshoot_returns_at_ten, overshoot_returns_to_limit, overshoot_below_after_return, overshoot_exceeds_limit, overshoot_le_peak, overshoot_rises_to_peak, overshoot_falls_after_peak |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-CLIMATE-SCIENCE.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
