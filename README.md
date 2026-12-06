# Kernel-R-Cryptography

Cryptographic consequences of the [kernel-R](https://github.com/HevisNico/kernel-R) learning cell: cells that write only while silent, stop on success and learn forward only.

- [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md): unclonability under full read access from the inverse problem of learning (a Goldreich reduction proved in Lean), hardness measurements, one-time memories made of learning, and the ideas that were tested and killed.

The cell model and its base theorems (order necessity, hidden memory, trace rigidity, the damage-map law, `OrderOTM.lean`) live in kernel-R, under `research/order-necessity/`.
